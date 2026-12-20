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
namespace RB2_H_c99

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

theorem pt0 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (81/128) 81 128 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 80 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (81/128) 81 128 (2793033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 80 128 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (81/128) 81 128 (673453/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2755339/16777216) :=
  rpow_hi 18 (by norm_num) (5/8) 80 128 (2755339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 82 128 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (5409965/8388608) :=
  rpow_hi 2 (by norm_num) (81/128) 81 128 (5409965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 82 128 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((3:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (8371277/16777216) :=
  rpow_hi 3 (by norm_num) (81/128) 81 128 (8371277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 82 128 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (436123/1048576) :=
  rpow_hi 4 (by norm_num) (81/128) 81 128 (436123/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 82 128 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3029515/8388608) :=
  rpow_hi 5 (by norm_num) (81/128) 81 128 (3029515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 82 128 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((6:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1349697/4194304) :=
  rpow_hi 6 (by norm_num) (81/128) 81 128 (1349697/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 82 128 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (612127/2097152) :=
  rpow_hi 7 (by norm_num) (81/128) 81 128 (612127/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 82 128 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((8:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2250109/8388608) :=
  rpow_hi 8 (by norm_num) (81/128) 81 128 (2250109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 82 128 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((9:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (4176991/16777216) :=
  rpow_hi 9 (by norm_num) (81/128) 81 128 (4176991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 82 128 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1953789/8388608) :=
  rpow_hi 10 (by norm_num) (81/128) 81 128 (1953789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 82 128 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((11:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3678865/16777216) :=
  rpow_hi 11 (by norm_num) (81/128) 81 128 (3678865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 82 128 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((12:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (217611/1048576) :=
  rpow_hi 12 (by norm_num) (81/128) 81 128 (217611/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 82 128 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((13:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3309809/16777216) :=
  rpow_hi 13 (by norm_num) (81/128) 81 128 (3309809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 82 128 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((14:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1579087/8388608) :=
  rpow_hi 14 (by norm_num) (81/128) 81 128 (1579087/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 82 128 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((15:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3023257/16777216) :=
  rpow_hi 15 (by norm_num) (81/128) 81 128 (3023257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 82 128 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((16:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (11337/65536) :=
  rpow_hi 16 (by norm_num) (81/128) 81 128 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 82 128 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((17:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1396519/8388608) :=
  rpow_hi 17 (by norm_num) (81/128) 81 128 (1396519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-387174549/400000000) ≤ Real.cos (3477/1024) ∧ Real.cos (3477/1024) ≤ (-2419840931/2500000000)) ∧ ((-627988749/2500000000) ≤ Real.sin (3477/1024) ∧ Real.sin (3477/1024) ≤ (-502390999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-1866687797/2000000000) ≤ Real.cos (2841/1024) ∧ Real.cos (2841/1024) ≤ (-1166679873/1250000000)) ∧ ((1794917597/5000000000) ≤ Real.sin (2841/1024) ∧ Real.sin (2841/1024) ≤ (717967039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((1091965959/1250000000) ≤ Real.cos (1041/2048) ∧ Real.cos (1041/2048) ≤ (8735727673/10000000000)) ∧ ((4866935589/10000000000) ≤ Real.sin (1041/2048) ∧ Real.sin (1041/2048) ≤ (486693559/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-442934909/500000000) ≤ Real.cos (3711/1024) ∧ Real.cos (3711/1024) ≤ (-8858698179/10000000000)) ∧ ((-2319669511/5000000000) ≤ Real.sin (3711/1024) ∧ Real.sin (3711/1024) ≤ (-4639339021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((9935925517/10000000000) ≤ Real.cos (3159/512) ∧ Real.cos (3159/512) ≤ (4967962759/5000000000)) ∧ ((-1130214189/10000000000) ≤ Real.sin (3159/512) ∧ Real.sin (3159/512) ≤ (-282553547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-903550891/2000000000) ≤ Real.cos (4177/2048) ∧ Real.cos (4177/2048) ≤ (-2258877227/5000000000)) ∧ ((8921316869/10000000000) ≤ Real.sin (4177/2048) ∧ Real.sin (4177/2048) ≤ (892131687/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-7233076237/10000000000) ≤ Real.cos (7995/2048) ∧ Real.cos (7995/2048) ≤ (-1808269059/2500000000)) ∧ ((-107894679/156250000) ≤ Real.sin (7995/2048) ∧ Real.sin (7995/2048) ≤ (-1381051891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((3711308327/5000000000) ≤ Real.cos (2841/512) ∧ Real.cos (2841/512) ≤ (1484523331/2000000000)) ∧ ((-6701101551/10000000000) ≤ Real.sin (2841/512) ∧ Real.sin (2841/512) ≤ (-134022031/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((1481222943/2000000000) ≤ Real.cos (1509/2048) ∧ Real.cos (1509/2048) ≤ (1851528679/2500000000)) ∧ ((3359667573/5000000000) ≤ Real.sin (1509/2048) ∧ Real.sin (1509/2048) ≤ (6719335147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-596070447/1250000000) ≤ Real.cos (4235/2048) ∧ Real.cos (4235/2048) ≤ (-190742543/400000000)) ∧ ((1757962473/2000000000) ≤ Real.sin (4235/2048) ∧ Real.sin (4235/2048) ≤ (4394906183/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-9900587789/10000000000) ≤ Real.cos (6723/2048) ∧ Real.cos (6723/2048) ≤ (-2475146947/2500000000)) ∧ ((-351635593/2500000000) ≤ Real.sin (6723/2048) ∧ Real.sin (6723/2048) ≤ (-1406542371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-306961127/1000000000) ≤ Real.cos (2253/512) ∧ Real.cos (2253/512) ≤ (-3069611269/10000000000)) ∧ ((-2379305133/2500000000) ≤ Real.sin (2253/512) ∧ Real.sin (2253/512) ≤ (-9517220531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((1322778701/2000000000) ≤ Real.cos (11131/2048) ∧ Real.cos (11131/2048) ≤ (3306946753/5000000000)) ∧ ((-3750213751/5000000000) ≤ Real.sin (11131/2048) ∧ Real.sin (11131/2048) ≤ (-7500427501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((1241709829/1250000000) ≤ Real.cos (59/512) ∧ Real.cos (59/512) ≤ (9933678633/10000000000)) ∧ ((1149795121/10000000000) ≤ Real.sin (59/512) ∧ Real.sin (59/512) ≤ (574897561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((657823449/1250000000) ≤ Real.cos (1041/1024) ∧ Real.cos (1041/1024) ≤ (5262587593/10000000000)) ∧ ((4251622391/5000000000) ≤ Real.sin (1041/1024) ∧ Real.sin (1041/1024) ≤ (8503244783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-221695621/250000000) ≤ Real.cos (2725/1024) ∧ Real.cos (2725/1024) ≤ (-8867824839/10000000000)) ∧ ((2310935017/5000000000) ≤ Real.sin (2725/1024) ∧ Real.sin (2725/1024) ≤ (924374007/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (81/128) 81 128 (650801/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((19:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1331893/8388608) :=
  rpow_hi 19 (by norm_num) (5/8) 80 128 (1331893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((8690200149/10000000000) ≤ Real.cos (265/512) ∧ Real.cos (265/512) ≤ (173804003/200000000)) ∧ ((4947769331/10000000000) ≤ Real.sin (265/512) ∧ Real.sin (265/512) ≤ (1236942333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-8808351371/10000000000) ≤ Real.cos (1861/512) ∧ Real.cos (1861/512) ≤ (-880835137/1000000000)) ∧ ((-2367115657/5000000000) ≤ Real.sin (1861/512) ∧ Real.sin (1861/512) ≤ (-4734231313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-2906523127/10000000000) ≤ Real.cos (9047/2048) ∧ Real.cos (9047/2048) ≤ (-1453261563/5000000000)) ∧ ((-9568287377/10000000000) ≤ Real.sin (9047/2048) ∧ Real.sin (9047/2048) ≤ (-598017961/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((9911285989/10000000000) ≤ Real.cos (273/2048) ∧ Real.cos (273/2048) ≤ (991128599/1000000000)) ∧ ((1329063593/10000000000) ≤ Real.sin (273/2048) ∧ Real.sin (273/2048) ≤ (664531797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((638514257/1250000000) ≤ Real.cos (2119/2048) ∧ Real.cos (2119/2048) ≤ (5108114057/10000000000)) ∧ ((1719385597/2000000000) ≤ Real.sin (2119/2048) ∧ Real.sin (2119/2048) ≤ (4298463993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-765121319/2500000000) ≤ Real.cos (1927/1024) ∧ Real.cos (1927/1024) ≤ (-122419411/400000000)) ∧ ((952015913/1000000000) ≤ Real.sin (1927/1024) ∧ Real.sin (1927/1024) ≤ (9520159131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-4785528343/5000000000) ≤ Real.cos (1759/512) ∧ Real.cos (1759/512) ≤ (-1914211337/2000000000)) ∧ ((-1448695441/5000000000) ≤ Real.sin (1759/512) ∧ Real.sin (1759/512) ≤ (-2897390881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (41/64) 82 128 (2633665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((18:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2693817/16777216) :=
  rpow_hi 18 (by norm_num) (81/128) 81 128 (2693817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-9696309001/10000000000) ≤ Real.cos (1735/512) ∧ Real.cos (1735/512) ≤ (-9696309/10000000)) ∧ ((-1222864647/5000000000) ≤ Real.sin (1735/512) ∧ Real.sin (1735/512) ≤ (-2445729293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (83/128) 83 128 (10703373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 82 128 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (83/128) 83 128 (8228799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 82 128 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (83/128) 83 128 (6828439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 82 128 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (83/128) 83 128 (1477139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 82 128 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((30982889/31250000) ≤ Real.cos (1575/256) ∧ Real.cos (1575/256) ≤ (9914524481/10000000000)) ∧ ((-1304685527/10000000000) ≤ Real.sin (1575/256) ∧ Real.sin (1575/256) ≤ (-652342763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (83/128) 83 128 (5249733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 82 128 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (83/128) 83 128 (4750359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 82 128 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-3686578561/5000000000) ≤ Real.cos (7953/2048) ∧ Real.cos (7953/2048) ≤ (-7373157121/10000000000)) ∧ ((-337774163/500000000) ≤ Real.sin (7953/2048) ∧ Real.sin (7953/2048) ≤ (-6755483259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (83/128) 83 128 (4356345/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 82 128 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((3636797881/5000000000) ≤ Real.cos (11319/2048) ∧ Real.cos (11319/2048) ≤ (7273595763/10000000000)) ∧ ((-343128273/500000000) ≤ Real.sin (11319/2048) ∧ Real.sin (11319/2048) ≤ (-6862565459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (83/128) 83 128 (4036017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 82 128 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((7558354481/10000000000) ≤ Real.cos (731/1024) ∧ Real.cos (731/1024) ≤ (3779177241/5000000000)) ∧ ((6547616171/10000000000) ≤ Real.sin (731/1024) ∧ Real.sin (731/1024) ≤ (1636904043/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (83/128) 83 128 (1884743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 82 128 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (83/128) 83 128 (1771787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 82 128 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-9931973333/10000000000) ≤ Real.cos (6673/2048) ∧ Real.cos (6673/2048) ≤ (-2482993333/2500000000)) ∧ ((-1164433653/10000000000) ≤ Real.sin (6673/2048) ∧ Real.sin (6673/2048) ≤ (-291108413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (83/128) 83 128 (418647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 82 128 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-3310244073/10000000000) ≤ Real.cos (35/8) ∧ Real.cos (35/8) ≤ (-413780509/1250000000)) ∧ ((-2359055481/2500000000) ≤ Real.sin (35/8) ∧ Real.sin (35/8) ≤ (-9436221923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (83/128) 83 128 (3179779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 82 128 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((401099857/625000000) ≤ Real.cos (5539/1024) ∧ Real.cos (5539/1024) ≤ (6417597713/10000000000)) ∧ ((-7669057283/10000000000) ≤ Real.sin (5539/1024) ∧ Real.sin (5539/1024) ≤ (-3834528641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (83/128) 83 128 (1515295/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 82 128 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((4980269547/5000000000) ≤ Real.cos (91/1024) ∧ Real.cos (91/1024) ≤ (1992107819/2000000000)) ∧ ((11093783/125000000) ≤ Real.sin (91/1024) ∧ Real.sin (91/1024) ≤ (887502641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (83/128) 83 128 (724499/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 82 128 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((2746550987/5000000000) ≤ Real.cos (1013/1024) ∧ Real.cos (1013/1024) ≤ (219724079/400000000)) ∧ ((1044523147/1250000000) ≤ Real.sin (1013/1024) ∧ Real.sin (1013/1024) ≤ (8356185177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (83/128) 83 128 (694805/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 82 128 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-261102949/1000000000) ≤ Real.cos (1879/1024) ∧ Real.cos (1879/1024) ≤ (-2611029489/10000000000)) ∧ ((4826554801/5000000000) ≤ Real.sin (1879/1024) ∧ Real.sin (1879/1024) ≤ (9653109603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (83/128) 83 128 (2672085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 82 128 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-1746678719/2000000000) ≤ Real.cos (337/128) ∧ Real.cos (337/128) ≤ (-4366696797/5000000000)) ∧ ((608890337/1250000000) ≤ Real.sin (337/128) ∧ Real.sin (337/128) ≤ (4871122697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (83/128) 83 128 (2574861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((18:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1316835/8388608) :=
  rpow_hi 18 (by norm_num) (41/64) 82 128 (1316835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-1212485151/1250000000) ≤ Real.cos (6937/2048) ∧ Real.cos (6937/2048) ≤ (-9699881207/10000000000)) ∧ ((-2431523097/10000000000) ≤ Real.sin (6937/2048) ∧ Real.sin (6937/2048) ≤ (-303940387/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (83/128) 83 128 (310769/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((19:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1272005/8388608) :=
  rpow_hi 19 (by norm_num) (41/64) 82 128 (1272005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((-2861720551/5000000000) ≤ Real.cos (8403/2048) ∧ Real.cos (8403/2048) ≤ (-5723441101/10000000000)) ∧ ((-1640027097/2000000000) ≤ Real.sin (8403/2048) ∧ Real.sin (8403/2048) ≤ (-2050033871/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (2404821/16777216) ≤ (((20:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (83/128) 83 128 (2404821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((20:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2461773/16777216) :=
  rpow_hi 20 (by norm_num) (41/64) 82 128 (2461773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((356210119/5000000000) ≤ Real.cos (9797/2048) ∧ Real.cos (9797/2048) ≤ (712420239/10000000000)) ∧ ((-9974590589/10000000000) ≤ Real.sin (9797/2048) ∧ Real.sin (9797/2048) ≤ (-2493647647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (1164965/8388608) ≤ (((21:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (83/128) 83 128 (1164965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((21:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2386017/16777216) :=
  rpow_hi 21 (by norm_num) (41/64) 82 128 (2386017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 84 128 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((2:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5351689/8388608) :=
  rpow_hi 2 (by norm_num) (83/128) 83 128 (5351689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 84 128 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((3:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2057201/4194304) :=
  rpow_hi 3 (by norm_num) (83/128) 83 128 (2057201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 84 128 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((4:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1707111/4194304) :=
  rpow_hi 4 (by norm_num) (83/128) 83 128 (1707111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 84 128 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((5:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5908561/16777216) :=
  rpow_hi 5 (by norm_num) (83/128) 83 128 (5908561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 84 128 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((6:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2624869/8388608) :=
  rpow_hi 6 (by norm_num) (83/128) 83 128 (2624869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 84 128 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((7:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1187591/4194304) :=
  rpow_hi 7 (by norm_num) (83/128) 83 128 (1187591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 84 128 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((8:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2178175/8388608) :=
  rpow_hi 8 (by norm_num) (83/128) 83 128 (2178175/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 84 128 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((9:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2018011/8388608) :=
  rpow_hi 9 (by norm_num) (83/128) 83 128 (2018011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 84 128 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((10:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3769491/16777216) :=
  rpow_hi 10 (by norm_num) (83/128) 83 128 (3769491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 84 128 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((11:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3543579/16777216) :=
  rpow_hi 11 (by norm_num) (83/128) 83 128 (3543579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 84 128 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((12:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3349181/16777216) :=
  rpow_hi 12 (by norm_num) (83/128) 83 128 (3349181/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 84 128 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((13:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (397473/2097152) :=
  rpow_hi 13 (by norm_num) (83/128) 83 128 (397473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 84 128 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((14:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3030595/16777216) :=
  rpow_hi 14 (by norm_num) (83/128) 83 128 (3030595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 84 128 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((15:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2898001/16777216) :=
  rpow_hi 15 (by norm_num) (83/128) 83 128 (2898001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 84 128 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((16:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2779225/16777216) :=
  rpow_hi 16 (by norm_num) (83/128) 83 128 (2779225/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 84 128 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((17:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1336045/8388608) :=
  rpow_hi 17 (by norm_num) (83/128) 83 128 (1336045/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (21/32) 84 128 (2517369/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((18:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1287433/8388608) :=
  rpow_hi 18 (by norm_num) (83/128) 83 128 (1287433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (21/32) 84 128 (2429615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((19:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2486157/16777216) :=
  rpow_hi 19 (by norm_num) (83/128) 83 128 (2486157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3143575241/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6245694687/10000000000) := imul_px (-3143575241/5000000000) (-6245694687/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1615963701/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-394468193/2500000000) := imul_px (-1615963701/10000000000) (-394468193/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1856424759/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3754305313/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1615963701/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-394468193/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1172652127/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4637112207/10000000000) := imul_px (-1172652127/2500000000) (-4637112207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1808241959/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (371633131/2000000000) := imul_nn (1808241959/10000000000) (371633131/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-97775899/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-441403447/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (96139129/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (280292883/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (728509771/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1850619611/5000000000) := imul_nn (728509771/2000000000) (1850619611/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1973208437/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1014773037/5000000000) := imul_nn (1973208437/10000000000) (1014773037/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (532957973/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (352304041/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (433097339/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2309838957/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-326607771/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1603638863/5000000000) := imul_px (-326607771/1000000000) (-1603638863/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1681157131/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1624998379/10000000000) := imul_px (-1681157131/10000000000) (-1624998379/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-120257569/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-194422699/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (121082391/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (342420289/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (319035593/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3240281523/10000000000) := imul_nn (319035593/1000000000) (3240281523/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-426257861/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-381934709/10000000000) := imul_px (-426257861/10000000000) (-381934709/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (517813617/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (22811489/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58071703/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (302905869/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1322878089/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1268051729/10000000000) := imul_px (-1322878089/10000000000) (-1268051729/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (20405647/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2669346591/10000000000) := imul_nn (20405647/78125000) (2669346591/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (316547499/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (395846099/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2669994519/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (148612623/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-201059533/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-976173749/5000000000) := imul_px (-201059533/1000000000) (-976173749/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1869539219/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1811592859/10000000000) := imul_px (-1869539219/10000000000) (-1811592859/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-372202667/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-184481551/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (8004553/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1160659601/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1810885893/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1867564419/10000000000) := imul_nn (1810885893/10000000000) (1867564419/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-869096783/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-336368629/2000000000) := imul_px (-869096783/5000000000) (-336368629/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1066480559/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1498601317/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-468869133/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-65147943/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1736598339/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (14337549/80000000) := imul_nn (1736598339/10000000000) (14337549/80000000) hp10 hc10 (by norm_num)
  have hi10 : (190657551/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (395071727/2500000000) := imul_nn (190657551/1250000000) (395071727/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1401539449/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1645397471/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (293761071/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (264775841/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-52475571/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-49941353/500000000) := imul_px (-52475571/500000000) (-49941353/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1935806811/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1989053961/10000000000) := imul_nn (1935806811/10000000000) (1989053961/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (876783739/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1145983941/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2523328953/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (121926293/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2101801073/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2056996639/10000000000) := imul_px (-2101801073/10000000000) (-2056996639/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-280397559/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-60121191/2500000000) := imul_px (-280397559/10000000000) (-60121191/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-69646719/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (234971243/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1121465697/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2807672561/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-666903229/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-310721513/5000000000) := imul_px (-666903229/10000000000) (-310721513/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-95516643/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-465340759/2500000000) := imul_px (-95516643/500000000) (-465340759/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-126892103/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-386471783/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (166299267/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37852381/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (603971333/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (251820999/2000000000) := imul_nn (603971333/5000000000) (251820999/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1473867277/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-355519721/2500000000) := imul_px (-1473867277/10000000000) (-355519721/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (96402921/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (218158303/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1141268743/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-475769359/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (223969231/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (366676461/2000000000) := imul_nn (223969231/1250000000) (366676461/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (31900281/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (195988339/10000000000) := imul_nn (31900281/2000000000) (195988339/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (198455969/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2706015517/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-490883669/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-13989051/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (184632567/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (971193739/10000000000) := imul_nn (184632567/2000000000) (971193739/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (722730577/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1495070167/10000000000) := imul_nn (722730577/5000000000) (1495070167/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (116308901/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (459651157/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (57961727/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1215289147/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-238071169/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-86992621/2000000000) := imul_px (-238071169/5000000000) (-86992621/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (49947333/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (821497409/5000000000) := imul_nn (49947333/312500000) (821497409/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2431580187/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3242246151/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (257751059/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (571656793/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1449280531/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-175242389/1250000000) := imul_px (-1449280531/10000000000) (-175242389/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (755381793/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (800625601/10000000000) := imul_nn (755381793/10000000000) (800625601/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (122787457/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1840307039/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (563478053/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1829454783/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-34505757/500000000) (-180344077/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (39313462059/10000000000) (51080021193/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-13043524779/5000000000) (-1577181501/625000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (12536297361/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (25484429023/10000000000) := iadd (12536297361/10000000000) (25484429023/10000000000) (iadd (38623346919/10000000000) (50719333039/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2741373869/2000000000) (5138302593/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-85755693/625000000) (-1034510487/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (6798436137/5000000000) (7205630409/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (165059507/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (13466731779/10000000000) := isub (165059507/5000000000) (13466731779/10000000000) (isub (1842672479/1250000000) (27063604053/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (514774517/10000000000) (2717401/50000000) hM hr18 (by norm_num)
  have u2 := imul_nn (5270244919/5000000000) (5588546523/5000000000) hT hi18 (by norm_num)
  have hY := iadd (2211052871/2000000000) (5860286623/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20232607257/10000000000) (-9781229241/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-300234601/10000000000) (-8667711/312500000) hM hi18 (by norm_num)
  have hYI := isub (-3991048101/2000000000) (-19262223881/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-121957154423/625000000) (-15595170331/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (17442321777/5000000000) (18541221619/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (136646745283/5000000000) (56560041447/2000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2635122459/10000000000) (2968915341/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (11037144521/400000000) (17860570161/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5374286303/10000000000) (-244530731/500000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-15622723209/1000000000) (-18406730823/1250000000) hw hi18 (by norm_num)
  have hZI := isub (141879560281/10000000000) (15133661747/1000000000) g3 g4 (by norm_num)
  have hPR2 : (397672901/500000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (5319950511/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1061808077/1000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (24144984521/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (397672901/500000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1061808077/1000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (5/8) (81/128) (28591/2048) (2755339/16777216) (397672901/500000000) (1061808077/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1565036521/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-621885269/1000000000) := imul_px (-1565036521/2500000000) (-621885269/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-790039231/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1541702057/10000000000) := imul_px (-790039231/5000000000) (-1541702057/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (934963479/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (378114731/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-790039231/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1541702057/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt54.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-927461121/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-458382917/1000000000) := imul_px (-927461121/2000000000) (-458382917/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (913066559/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1876578981/10000000000) := imul_nn (913066559/5000000000) (1876578981/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-897451689/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-40134093/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (961151/39062500) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (83719231/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3620509671/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1839344223/5000000000) := imul_nn (3620509671/10000000000) (1839344223/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (479956581/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (987906107/5000000000) := imul_nn (479956581/2500000000) (987906107/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1361528991/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1438003293/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (108294049/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1155344569/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-648464911/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-796210827/2500000000) := imul_px (-648464911/2000000000) (-796210827/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-406293357/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1570813693/10000000000) := imul_px (-406293357/2500000000) (-1570813693/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-519266573/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-154418361/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16897111/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (147975089/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3140975857/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (398813063/1250000000) := imul_nn (3140975857/10000000000) (398813063/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-228699379/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12931559/312500000) := imul_px (-228699379/5000000000) (-12931559/312500000) hp6 hs6 (by norm_num)
  have hS6 : (655427321/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1440833891/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (41654397/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (326065557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt66.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt66.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt66.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt66.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-634051317/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-242988269/2000000000) := imul_px (-634051317/5000000000) (-242988269/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2589336271/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (330679297/1250000000) := imul_nn (2589336271/10000000000) (330679297/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (27072133/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1666726437/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (534529013/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2971499933/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-500678913/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1945511221/10000000000) := imul_px (-500678913/2500000000) (-1945511221/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-362495777/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1755694463/10000000000) := imul_px (-362495777/2000000000) (-1755694463/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-324554501/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-17424049/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (43008309/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (121580547/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt72.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt72.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt72.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt72.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (351166049/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1812059397/10000000000) := imul_nn (351166049/2000000000) (1812059397/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1734373139/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-104894747/625000000) := imul_px (-1734373139/10000000000) (-104894747/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1106721243/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1533274613/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-874206959/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-231255241/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt75.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt75.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (432113277/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1783191387/10000000000) := imul_nn (432113277/2500000000) (1783191387/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (58866207/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (381430951/2500000000) := imul_nn (58866207/400000000) (381430951/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2835174351/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1658233/5000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (74681027/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (531606661/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-499794893/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-38012251/400000000) := imul_px (-499794893/5000000000) (-38012251/400000000) hp11 hc11 (by norm_num)
  have hi11 : (383095641/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (491867821/2500000000) := imul_nn (383095641/2000000000) (491867821/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (367116913/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (94646389/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2512926421/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1515342303/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt81.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-412995203/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-202155679/1000000000) := imul_px (-412995203/2000000000) (-202155679/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-120806843/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1589567/78125000) := imul_px (-120806843/5000000000) (-1589567/78125000) hp12 hs12 (by norm_num)
  have hS12 : (-4587829/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (68920587/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (454262547/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (282722003/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt84.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-42777241/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-159885789/2500000000) := imul_px (-42777241/625000000) (-159885789/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1861841313/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-181356507/1000000000) := imul_px (-1861841313/10000000000) (-181356507/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-456913653/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-294940221/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (204735711/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (12670687/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (144808241/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (302001373/2500000000) := imul_nn (144808241/1250000000) (302001373/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1464621849/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-353564489/2500000000) := imul_px (-1464621849/10000000000) (-353564489/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (122319311/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (913065271/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1055150427/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-100150749/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt90.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt90.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt90.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt90.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (439336969/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1797594233/10000000000) := imul_nn (439336969/2500000000) (1797594233/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (24868517/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (39882987/2500000000) := imul_nn (24868517/2000000000) (39882987/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1000993249/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (169416219/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-465403921/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-30133881/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt93.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt93.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt93.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt93.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (929957443/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (195373351/2000000000) := imul_nn (929957443/10000000000) (195373351/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (698552331/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1445537703/10000000000) := imul_nn (698552331/5000000000) (1445537703/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2931943941/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3687526259/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (23314841/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (240893331/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1354013549/10000000000) (-1053667353/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (812945701/1250000000) (8403477987/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (929957443/625000000) (195373351/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (20028871147/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (31383156701/10000000000) := iadd (20028871147/10000000000) (31383156701/10000000000) (iadd (5149552059/10000000000) (15753288621/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20446300471/5000000000) (25727607829/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-4422651/100000000) (-167575419/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (698552331/312500000) (1445537703/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17931573113/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (14771903083/5000000000) := isub (17931573113/10000000000) (14771903083/5000000000) (isub (41060176361/10000000000) (25948740379/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-179346631/5000000000) (-5221929/156250000) hM hr16 (by norm_num)
  have u2 := imul_nn (9742894913/5000000000) (10085413503/5000000000) hT hi16 (by norm_num)
  have hY := iadd (4781774141/2500000000) (396732471/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12970363477/10000000000) (681552971/500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-33173961/625000000) (-502084487/10000000000) hM hi16 (by norm_num)
  have hYI := isub (3368111991/2500000000) (3540460699/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949453664423/10000000000) (-121721022129/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (9261856079/2500000000) (4905653/1250000) hT h2s (by norm_num)
  have g1 := imul_py (-190435647519/10000000000) (-181112592797/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (2587956461/5000000000) (709130637/1250000000) hwi hi16 (by norm_num)
  have hZ := iadd (-185259734597/10000000000) (-175439547701/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1722626399/5000000000) (1916867731/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-140900438609/5000000000) (-272091211967/10000000000) hw hi16 (by norm_num)
  have hZI := isub (55107292953/2000000000) (7140865317/250000000) g3 g4 (by norm_num)
  have hPR2 : (228641623/250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (836234431/400000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3071434367/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (24295262459/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (228641623/250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3071434367/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (81/128) (41/64) (57155/4096) (11337/65536) (228641623/250000000) (3071434367/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6253196331/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6211964239/10000000000) := imul_px (-6253196331/10000000000) (-6211964239/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-401809147/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-62774053/400000000) := imul_px (-401809147/2500000000) (-62774053/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3746803669/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3788035761/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-401809147/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-62774053/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4650521793/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-287342677/625000000) := imul_px (-4650521793/10000000000) (-287342677/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1792788483/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (230285683/1250000000) := imul_nn (1792788483/10000000000) (230285683/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-225929531/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-809447071/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (37110379/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (272934139/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3603311119/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3661369569/10000000000) := imul_nn (3603311119/10000000000) (3661369569/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1951952927/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (125480241/625000000) := imul_nn (1951952927/10000000000) (125480241/625000000) hp4 hs4 (by norm_num)
  have hS4 : (539918599/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1425961249/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1068752411/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (456123599/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1612633907/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-633440613/2000000000) := imul_px (-1612633907/5000000000) (-633440613/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-830075471/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1604694163/10000000000) := imul_px (-830075471/5000000000) (-1604694163/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-525674819/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-315280567/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (11933847/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (84490479/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (786501917/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1597619917/5000000000) := imul_nn (786501917/2500000000) (1597619917/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-420332643/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-376625539/10000000000) := imul_px (-420332643/10000000000) (-376625539/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2620332849/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2879959267/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57021237/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (299298293/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1302919303/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1248919909/10000000000) := imul_px (-1302919303/10000000000) (-1248919909/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1286257623/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1314536551/5000000000) := imul_nn (1286257623/5000000000) (1314536551/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (658706773/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (815519679/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2629536483/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (585674279/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1978196243/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-120055391/625000000) := imul_px (-1978196243/10000000000) (-120055391/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-114963321/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-891199909/5000000000) := imul_px (-114963321/625000000) (-891199909/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-660782697/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-144923449/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (790123347/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1145971577/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (890033023/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1835779479/10000000000) := imul_nn (890033023/5000000000) (1835779479/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1708610449/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-103326219/625000000) := imul_px (-1708610449/10000000000) (-103326219/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1119283349/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1545932581/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-459243551/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-507247927/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1705637913/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1760242317/10000000000) := imul_nn (1705637913/10000000000) (1760242317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (749033879/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (776056741/5000000000) := imul_nn (749033879/5000000000) (776056741/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1412460631/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1653087449/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (36223791/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (208973111/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-128754163/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-980289819/10000000000) := imul_px (-128754163/1250000000) (-980289819/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1899880153/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1952138667/10000000000) := imul_nn (1899880153/10000000000) (1952138667/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (897443979/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2325885079/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2479460809/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1498502111/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2061391761/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2017448543/10000000000) := imul_px (-2061391761/10000000000) (-2017448543/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-8593957/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-58965293/2500000000) := imul_px (-8593957/312500000) (-58965293/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-266503803/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (38554567/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (440890837/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (55222861/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-163418103/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-152278517/2500000000) := imul_px (-163418103/2500000000) (-152278517/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1872433413/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-364887001/2000000000) := imul_px (-1872433413/10000000000) (-364887001/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-184035243/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-75169383/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (83005193/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (187341609/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1183292851/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1233411/10000000) := imul_nn (1183292851/10000000000) (1233411/10000000) hp14 hc14 (by norm_num)
  have hi14 : (-1443790723/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-139305931/1000000000) := imul_px (-1443790723/10000000000) (-139305931/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (65779159/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (233183367/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1111769951/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-91270253/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (219280567/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (359000349/2000000000) := imul_nn (219280567/1250000000) (359000349/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (156162337/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (95942731/5000000000) := imul_nn (156162337/10000000000) (95942731/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (504340293/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2727735213/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-477803807/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-264465803/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (903381231/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (475191607/5000000000) := imul_nn (903381231/10000000000) (475191607/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1414487701/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (731517067/5000000000) := imul_nn (1414487701/10000000000) (731517067/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2920742403/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3678118427/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (458880087/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1198568331/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-232859457/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6647519/156250000) := imul_px (-232859457/5000000000) (-6647519/156250000) hp17 hc17 (by norm_num)
  have hi17 : (1563325541/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (803513677/5000000000) := imul_nn (1563325541/10000000000) (803513677/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2455023489/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3252677211/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (505551407/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (561119137/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-597171207/5000000000) (-441137033/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (2821756901/1000000000) (39167376089/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-3958610769/5000000000) (-113007823/156250000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9553002529/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (31052601351/10000000000) := iadd (9553002529/5000000000) (31052601351/10000000000) (iadd (6755806649/2500000000) (38285102023/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8564261933/2500000000) (4540883503/1000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-515089833/5000000000) (-726730147/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (26576534197/10000000000) (13659732509/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7664312861/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19862480499/10000000000) := isub (7664312861/10000000000) (19862480499/10000000000) (isub (34983777879/10000000000) (5804876837/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (152892937/10000000000) (42751541/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (21814421703/10000000000) (22434823769/10000000000) hT hi17 (by norm_num)
  have hY := iadd (274591433/125000000) (22605829933/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26006581/40000000) (-5936546069/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-590080357/10000000000) (-140455029/2500000000) hM hi17 (by norm_num)
  have hYI := isub (-2969912567/5000000000) (-334154107/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390258743763/2000000000) (-1949375539421/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2316558361/625000000) (9815940857/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (82934469993/10000000000) (90875439163/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1448613941/2500000000) (1261958837/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (88728925757/10000000000) (24296308337/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1828587727/10000000000) (-1576895049/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-313578238183/10000000000) (-304750856977/10000000000) hw hi17 (by norm_num)
  have hZI := isub (1211689077/40000000) (156000671567/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1647607161/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (10272671117/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11822458801/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4872362283/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1647607161/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11822458801/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (81/128) (41/64) (28591/2048) (1396519/8388608) (1647607161/2000000000) (11822458801/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-50243219/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6238285993/10000000000) := imul_px (-50243219/80000000) (-6238285993/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-328927877/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-16042471/100000000) := imul_px (-328927877/2000000000) (-16042471/100000000) hp2 hs2 (by norm_num)
  have hS2 : (29756781/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3761714007/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-328927877/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-16042471/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4703844243/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-930095493/2000000000) := imul_px (-4703844243/10000000000) (-930095493/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (887061839/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (113991803/625000000) := imul_nn (887061839/5000000000) (113991803/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-492123309/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-444381729/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (129484293/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (54905437/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1812025407/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (736457919/2000000000) := imul_nn (1812025407/5000000000) (736457919/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1003798811/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1031554203/5000000000) := imul_nn (1003798811/5000000000) (1031554203/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (659951049/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2793526137/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (427416383/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1141365077/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3249116761/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-319000269/1000000000) := imul_px (-3249116761/10000000000) (-319000269/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1714532609/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-331564867/2000000000) := imul_px (-1714532609/10000000000) (-331564867/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-121862513/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-396476553/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (211274653/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (624905819/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3195027003/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (811158007/2500000000) := imul_nn (3195027003/10000000000) (811158007/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-388614671/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-344169859/10000000000) := imul_px (-388614671/10000000000) (-344169859/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1292857219/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (113926219/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6786927/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7018399/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt103.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1356090533/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1301668629/10000000000) := imul_px (-1356090533/10000000000) (-1301668629/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2595347991/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (132630521/500000000) := imul_nn (2595347991/10000000000) (132630521/500000000) hp7 hs7 (by norm_num)
  have hS7 : (245924781/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (773243423/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1314641313/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (146667319/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-496325113/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1926952399/10000000000) := imul_px (-496325113/2500000000) (-1926952399/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-948281681/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-114899921/625000000) := imul_px (-948281681/5000000000) (-114899921/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-755676547/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-380465553/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (22897477/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (273736911/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (73428483/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (236554159/1250000000) := imul_nn (73428483/400000000) (236554159/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-855514261/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-82738301/500000000) := imul_px (-855514261/5000000000) (-82738301/500000000) hp9 hs9 (by norm_num)
  have hS9 : (135004441/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1511967719/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-489154629/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-69977297/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (856485911/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (176841663/1000000000) := imul_nn (856485911/5000000000) (176841663/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1551799369/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1606797199/10000000000) := imul_nn (1551799369/10000000000) (1606797199/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (55860147/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3280384349/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (573490111/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1046978823/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1081331097/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1029978653/10000000000) := imul_px (-1081331097/10000000000) (-1029978653/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (383773089/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (394498333/2000000000) := imul_nn (383773089/2000000000) (394498333/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1711676253/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (35162589/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (623088889/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (377433811/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2097396787/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2052193677/10000000000) := imul_px (-2097396787/10000000000) (-2052193677/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62973541/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-137487603/5000000000) := imul_px (-62973541/2000000000) (-137487603/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-192860267/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (198212019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2177487851/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1372247641/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-634066909/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-73704447/1250000000) := imul_px (-634066909/10000000000) (-73704447/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-480199303/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1872353899/10000000000) := imul_px (-480199303/2500000000) (-1872353899/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1019787443/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-391423557/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (256690639/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (872141383/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1232474867/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1283693213/10000000000) := imul_nn (1232474867/10000000000) (1283693213/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-145254589/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-35020667/250000000) := imul_px (-145254589/1000000000) (-35020667/250000000) hp14 hs14 (by norm_num)
  have hS14 : (3323241/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (111533707/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1195855251/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-528685297/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (357617121/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1830253153/10000000000) := imul_nn (357617121/2000000000) (1830253153/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (190876183/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (114140159/5000000000) := imul_nn (190876183/10000000000) (114140159/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2000773029/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2722522809/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-251244767/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-300404979/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (896862391/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (944065527/10000000000) := imul_nn (896862391/10000000000) (944065527/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1462568043/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1511693811/10000000000) := imul_nn (1462568043/10000000000) (1511693811/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (144881771/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (229161771/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18303559/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4731597/39062500) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-126545669/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-92979323/2000000000) := imul_px (-126545669/2500000000) (-92979323/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (24835299/156250000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (408600349/2500000000) := imul_nn (24835299/156250000) (408600349/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (298931593/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3201691721/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2047048111/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (711422557/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-731869037/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-708290981/5000000000) := imul_px (-731869037/5000000000) (-708290981/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (728251753/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (604053/7812500) := imul_nn (728251753/10000000000) (604053/7812500) hp18 hs18 (by norm_num)
  have hS18 : (92771467/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1785109759/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (346912483/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (904719517/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp116 rp117 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-766199601/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-744554801/5000000000) := imul_px (-766199601/5000000000) (-744554801/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-446184071/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-101589651/2500000000) := imul_px (-446184071/10000000000) (-101589651/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-151171133/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (296000157/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2329115793/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (401564933/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-111000059/10000000000) (2267567/100000000) hM hS19 (by norm_num)
  have e2 := imul_nn (1016109461/312500000) (22434695559/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-14557792419/5000000000) (-14146541219/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (657783571/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (840153269/500000000) := iadd (657783571/2000000000) (840153269/500000000) (iadd (32404502693/10000000000) (22548073909/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-422282683/500000000) (2067123167/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1204694799/10000000000) (-171044441/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-8477497349/10000000000) (-1930203369/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (130382021/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (6908219241/5000000000) := isub (130382021/10000000000) (6908219241/5000000000) (isub (-1518086291/2000000000) (5338941133/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (546782431/10000000000) (574649701/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-6231871221/10000000000) (-1134589731/2000000000) hT hi19 (by norm_num)
  have hY := iadd (-568508879/1000000000) (-2549149477/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21403082507/10000000000) (-20788638979/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (149209799/10000000000) (167319027/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-10785200767/5000000000) (-10468924389/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953155394197/10000000000) (-1951236345767/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17450561523/5000000000) (18549976349/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11622419113/400000000) (59860275349/2000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1655340793/10000000000) (-1418237163/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (36113142129/1250000000) (148941569791/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5685193791/10000000000) (-81205621/156250000) hwi hr19 (by norm_num)
  have g4 := imul_nx (79290167753/10000000000) (21786670627/2500000000) hw hi19 (by norm_num)
  have hZI := isub (-92831876299/10000000000) (-84487327497/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3552597563/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (10476057387/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10192149057/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (6057770199/2500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3552597563/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10192149057/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (5/8) (81/128) (57209/4096) (1331893/8388608) (3552597563/5000000000) (10192149057/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt118.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt118.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt118.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt118.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1254436857/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1557623263/2500000000) := imul_px (-1254436857/2000000000) (-1557623263/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-418558821/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-408933403/2500000000) := imul_px (-418558821/2500000000) (-408933403/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (745563143/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (942376737/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-418558821/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-408933403/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt119.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt119.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt119.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt119.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4716969481/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4663451241/10000000000) := imul_px (-4716969481/10000000000) (-4663451241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (86976777/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1789851591/10000000000) := imul_nn (86976777/500000000) (1789851591/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-494576883/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-893944293/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2040633/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (154117979/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1802347123/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (915892757/2500000000) := imul_nn (1802347123/5000000000) (915892757/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (510209417/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (419495521/2000000000) := imul_nn (510209417/2500000000) (419495521/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2043391/7812500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (553925347/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (526534481/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (35181181/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt121.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-6309891/19531250) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-792965541/2500000000) := imul_px (-6309891/19531250) (-792965541/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1748704679/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1692619947/10000000000) := imul_px (-1748704679/10000000000) (-1692619947/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-2402827/39062500) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-402235429/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (71486649/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (558975637/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt122.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt122.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt122.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt122.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3199465003/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (649730471/2000000000) := imul_nn (3199465003/10000000000) (649730471/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-10907807/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-152536957/5000000000) := imul_px (-10907807/312500000) (-152536957/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2584341291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1423208463/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8383421/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (253901723/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-347317313/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-667446567/5000000000) := imul_px (-347317313/2500000000) (-667446567/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (515653911/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2635532127/10000000000) := imul_nn (515653911/2000000000) (2635532127/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1195072039/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (94470237/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (161665811/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (57788677/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1958579471/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-19004011/100000000) := imul_px (-1958579471/10000000000) (-19004011/100000000) hp8 hc8 (by norm_num)
  have hi8 : (-481010237/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-373187253/2000000000) := imul_px (-481010237/2500000000) (-373187253/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-95438429/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-97219327/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (165653007/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (204699517/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt125.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt125.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt125.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt125.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1859086829/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1916338951/10000000000) := imul_nn (1859086829/10000000000) (1916338951/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-842353611/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-325593931/2000000000) := imul_px (-842353611/5000000000) (-325593931/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1095579397/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1527461643/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-511047597/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-60447207/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt126.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt126.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt126.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt126.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (84445989/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1744267813/10000000000) := imul_nn (84445989/500000000) (1744267813/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (788971641/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (816489657/5000000000) := imul_nn (788971641/5000000000) (816489657/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2784499177/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (204483091/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (69481011/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (257126811/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-277848841/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1060446649/10000000000) := imul_px (-277848841/2500000000) (-1060446649/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (951123949/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1955654653/10000000000) := imul_nn (951123949/5000000000) (1955654653/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1673103813/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2211282807/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1229047993/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2984161897/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt128.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt128.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt128.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt128.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-83706843/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1023442713/5000000000) := imul_px (-83706843/400000000) (-1023442713/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-348946951/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-307685751/10000000000) := imul_px (-348946951/10000000000) (-307685751/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-209783631/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (164397381/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (421829807/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1338238073/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-601679573/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55703263/1000000000) := imul_px (-601679573/10000000000) (-55703263/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-965451959/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1882593313/10000000000) := imul_px (-965451959/5000000000) (-1882593313/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-204249367/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-392635249/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (178245117/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (793882833/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (157178971/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (327123033/2500000000) := imul_nn (157178971/1250000000) (327123033/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-286015699/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-8616461/62500000) := imul_px (-286015699/2000000000) (-8616461/62500000) hp14 hs14 (by norm_num)
  have hS14 : (236184933/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (915856883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-625916689/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-584750927/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt131.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt131.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt131.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt131.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (891896199/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (456599447/2500000000) := imul_nn (891896199/5000000000) (456599447/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (55867037/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (65245057/2500000000) := imul_nn (55867037/2500000000) (65245057/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2019977331/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2742254671/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-102836523/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-323770699/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt132.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt132.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt132.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt132.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (869679243/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (45861433/500000000) := imul_nn (869679243/10000000000) (45861433/500000000) hp16 hc16 (by norm_num)
  have hi16 : (1478829853/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (38204857/250000000) := imul_nn (1478829853/10000000000) (38204857/250000000) hp16 hs16 (by norm_num)
  have hS16 : (1444828287/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3659483331/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (450464623/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1204423581/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt133.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt133.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt133.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt133.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-134012353/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-494669497/10000000000) := imul_px (-134012353/2500000000) (-494669497/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1580064039/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1625237483/10000000000) := imul_nn (1580064039/10000000000) (1625237483/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1176803581/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1582406917/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1015264331/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (353707633/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt134.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt134.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt134.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt134.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1477664301/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-715355821/5000000000) := imul_px (-1477664301/10000000000) (-715355821/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (87607171/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (372734989/5000000000) := imul_nn (87607171/1250000000) (372734989/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (875942861/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (108381387/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (273138603/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1787565521/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp116 rp117 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt135.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt135.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt135.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt135.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1524170609/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-740284919/5000000000) := imul_px (-1524170609/10000000000) (-740284919/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-237506303/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-434904681/10000000000) := imul_px (-237506303/5000000000) (-434904681/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-162056937/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (126766177/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (141023339/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3140226361/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-95074633/10000000000) (121542703/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (31514860159/10000000000) (43880370117/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-28959241571/10000000000) (-14065413461/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (492108791/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (15992628601/10000000000) := iadd (492108791/2000000000) (15992628601/10000000000) (iadd (15709892763/5000000000) (44123455523/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-905809653/1000000000) (3542768021/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-588792443/5000000000) (-207128029/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-4512619757/5000000000) (-8263188939/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (1344181/400000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (13745592421/10000000000) := isub (1344181/400000000) (13745592421/10000000000) (isub (-4114792207/5000000000) (4720352907/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (543646737/10000000000) (571563979/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-3318825869/5000000000) (-6074331517/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-6094005001/10000000000) (-2751383769/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10649100217/5000000000) (-20679179653/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (79845781/5000000000) (2783277/156250000) hM hi19 (by norm_num)
  have hYI := isub (-10738165081/5000000000) (-4167774243/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954997186661/10000000000) (-488269317299/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (34917602539/10000000000) (37117462159/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (57833345921/2000000000) (297974925259/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1763126243/10000000000) (-1518582879/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (143701801681/5000000000) (14822817119/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5657334491/10000000000) (-5169794913/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (1327191323/156250000) (23216207709/2500000000) hw hi19 (by norm_num)
  have hZI := isub (-98522165327/10000000000) (-18022007917/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1618117461/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (10169939109/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10020925371/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (24088538031/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1618117461/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10020925371/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (5/8) (81/128) (14309/1024) (1331893/8388608) (1618117461/2500000000) (10020925371/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1561621167/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1240919111/2000000000) := imul_px (-1561621167/2500000000) (-1240919111/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1635757407/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-99723951/625000000) := imul_px (-1635757407/10000000000) (-99723951/625000000) hp2 hs2 (by norm_num)
  have hS2 : (938378833/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (759080889/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1635757407/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-99723951/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1165911103/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1152683467/2500000000) := imul_px (-1165911103/2500000000) (-1152683467/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1758961781/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (452070441/2500000000) := imul_nn (1758961781/10000000000) (452070441/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-22753227/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-815329423/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (61602187/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (53174637/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (179250617/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1821312033/5000000000) := imul_nn (179250617/500000000) (1821312033/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1985971671/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (408176931/2000000000) := imul_nn (1985971671/10000000000) (408176931/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (133744163/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2827294643/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (421835209/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2253583203/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1604259397/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1575071939/5000000000) := imul_px (-1604259397/5000000000) (-1575071939/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-169310939/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1637109961/10000000000) := imul_px (-169310939/1000000000) (-1637109961/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-266817767/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-64569847/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (83213331/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (308236621/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (315061381/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (399941233/1250000000) := imul_nn (315061381/1000000000) (399941233/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-191606357/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-339385649/10000000000) := imul_px (-191606357/5000000000) (-339385649/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (654244569/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2876680629/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (32853941/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (277087593/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt103.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1335630659/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1282029611/10000000000) := imul_px (-1335630659/10000000000) (-1282029611/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1278095247/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2612589437/10000000000) := imul_nn (1278095247/5000000000) (2612589437/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1281347617/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (797325509/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (517808887/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (288967703/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1953308971/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1895900389/10000000000) := imul_px (-1953308971/10000000000) (-1895900389/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-933000903/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1808773729/10000000000) := imul_px (-933000903/5000000000) (-1808773729/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-335980677/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-301249371/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (723042629/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1080903301/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1804469707/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (930112539/5000000000) := imul_nn (1804469707/10000000000) (930112539/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-840953869/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-162660321/1000000000) := imul_px (-840953869/5000000000) (-162660321/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1132508353/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1558975707/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-958865109/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-545699909/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (336486523/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (86844461/500000000) := imul_nn (336486523/2000000000) (86844461/500000000) hp10 hc10 (by norm_num)
  have hi10 : (190516697/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1578151147/10000000000) := imul_nn (190516697/1250000000) (1578151147/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (351867621/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3295864927/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (565268467/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (516225619/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1061262433/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-252715817/2500000000) := imul_px (-1061262433/10000000000) (-252715817/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1883253201/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (387176751/2000000000) := imul_nn (1883253201/10000000000) (387176751/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (350735707/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2285001659/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (612130417/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2968334993/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-257134019/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-503184481/2500000000) := imul_px (-257134019/1250000000) (-503184481/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-154407023/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-53937699/2000000000) := imul_px (-154407023/5000000000) (-53937699/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-303393617/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (54452747/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1069853811/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1349323249/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-310743769/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-288968827/5000000000) := imul_px (-310743769/5000000000) (-288968827/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1882690161/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1835207819/10000000000) := imul_px (-1882690161/10000000000) (-1835207819/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-184976231/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-305673919/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (257017461/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (863438679/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1207324437/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1257497457/10000000000) := imul_nn (1207324437/10000000000) (1257497457/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-88931527/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-343060197/2500000000) := imul_px (-88931527/625000000) (-343060197/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (141221641/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (475911769/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1165886971/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-508802109/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (875326543/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1791938099/10000000000) := imul_nn (875326543/5000000000) (1791938099/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (93440151/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (27937679/1250000000) := imul_nn (93440151/5000000000) (27937679/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (127068523/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2743761637/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-979006669/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-285300677/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (175528871/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (923836299/10000000000) := imul_nn (175528871/2000000000) (923836299/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1431228023/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (147930157/1000000000) := imul_nn (1431228023/10000000000) (147930157/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2910740723/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (229224871/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (226110677/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1194000893/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-247550813/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-113679861/2500000000) := imul_px (-247550813/5000000000) (-113679861/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (38866597/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (799311027/5000000000) := imul_nn (38866597/250000000) (799311027/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2415639097/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (803219623/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1003442617/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2792622947/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-589864411/5000000000) (-8681203/100000000) hM hS17 (by norm_num)
  have e2 := imul_nn (28017019397/10000000000) (19502339621/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-4208363821/5000000000) (-1932557637/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (18420562933/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (15203164197/5000000000) := iadd (18420562933/10000000000) (15203164197/5000000000) (iadd (1073491623/400000000) (19068279471/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1053856467/312500000) (11218601419/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1025416239/10000000000) (-36061219/500000000) hM hI17 (by norm_num)
  have f3 := icmul (660732149/250000000) (13588287459/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3634028203/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3894107191/2000000000) := isub (3634028203/5000000000) (3894107191/2000000000) (isub (8611157831/2500000000) (9179964383/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (408537/25000000) (181795129/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5425951537/2500000000) (22328019797/10000000000) hT hi17 (by norm_num)
  have hY := iadd (5466805237/2500000000) (11254907463/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3457552359/5000000000) (-3174043853/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-146748509/2500000000) (-558707331/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-6356397387/10000000000) (-576109367/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488283660561/2500000000) (-1951215593813/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37082443237/10000000000) (39282302857/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (44362783497/5000000000) (48350006859/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1441268377/2500000000) (392484723/625000000) hwi hi17 (by norm_num)
  have hZ := iadd (47245320251/5000000000) (51489884643/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-972436601/5000000000) (-1686210797/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-312232411353/10000000000) (-303348440579/10000000000) hw hi17 (by norm_num)
  have hZI := isub (301403567377/10000000000) (77636550139/2500000000) g3 g4 (by norm_num)
  have hPR2 : (1907211221/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (19977520711/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2906517927/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (12085509973/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1907211221/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2906517927/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (81/128) (41/64) (57209/4096) (1396519/8388608) (1907211221/2500000000) (2906517927/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt118.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt118.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt118.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt118.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-77978887/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3098422351/5000000000) := imul_px (-77978887/125000000) (-3098422351/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1665193471/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-813449841/5000000000) := imul_px (-1665193471/10000000000) (-813449841/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (47021113/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1901577649/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1665193471/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-813449841/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt119.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt119.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt119.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt119.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-116916437/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-144487399/312500000) := imul_px (-116916437/250000000) (-144487399/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1724669239/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1774555223/10000000000) := imul_nn (1724669239/10000000000) (1774555223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-22874211/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-82044147/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7434471/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (147655541/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1782932141/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (724821427/2000000000) := imul_nn (1782932141/5000000000) (724821427/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2018853653/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2074883631/10000000000) := imul_nn (2018853653/10000000000) (2074883631/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1325447921/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (560733133/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2078329421/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (555634793/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt121.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3190296791/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3132230017/10000000000) := imul_px (-3190296791/10000000000) (-3132230017/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-863427239/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-334294161/2000000000) := imul_px (-863427239/5000000000) (-334294161/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-539400949/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-2566909/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (351474943/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (551068367/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt122.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt122.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt122.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt122.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1577495059/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1601747153/5000000000) := imul_nn (1577495059/5000000000) (1601747153/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4302473/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-60166633/2000000000) := imul_px (-4302473/125000000) (-60166633/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2615589169/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1437464977/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7277103/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (125117601/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1368308797/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32868821/250000000) := imul_px (-1368308797/10000000000) (-32868821/250000000) hp7 hc7 (by norm_num)
  have hi7 : (2539369731/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (259576881/1000000000) := imul_nn (2539369731/10000000000) (259576881/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (311820093/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (780088557/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1273323417/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (711501003/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp70 rp71 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1927018577/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1869776953/10000000000) := imul_px (-1927018577/10000000000) (-1869776953/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-946518307/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1835867503/10000000000) := imul_px (-946518307/5000000000) (-1835867503/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-135947641/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-309599839/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (32680511/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1010136509/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt125.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt125.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt125.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt125.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1827446641/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (376744779/2000000000) := imul_nn (1827446641/10000000000) (376744779/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1656034413/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-800131449/5000000000) := imul_px (-1656034413/10000000000) (-800131449/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (286927109/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (196765507/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1002424193/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-590126389/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt126.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt126.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt126.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt126.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (829404689/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1713170929/10000000000) := imul_nn (829404689/5000000000) (1713170929/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (154981139/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (801933243/5000000000) := imul_nn (154981139/1000000000) (801933243/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1403258907/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (657458997/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (547387197/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1013740097/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1090768731/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1040765809/10000000000) := imul_px (-1090768731/10000000000) (-1040765809/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (93347203/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (239919903/1250000000) := imul_nn (93347203/500000000) (239919903/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1715749083/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (280816147/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2414331257/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2933099321/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt128.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt128.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt128.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt128.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2052437297/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-200753173/1000000000) := imul_px (-2052437297/10000000000) (-200753173/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-342238083/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-9430317/312500000) := imul_px (-342238083/10000000000) (-9430317/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-168344107/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (119498723/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1036046587/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2631329177/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29487137/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-21839261/400000000) := imul_px (-29487137/500000000) (-21839261/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-946298179/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-184524409/1000000000) := imul_px (-946298179/5000000000) (-184524409/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-463215477/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-306984079/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11218551/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (786085087/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (153971507/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (256358063/2000000000) := imul_nn (153971507/1250000000) (256358063/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1400895519/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1350500747/10000000000) := imul_px (-1400895519/10000000000) (-1350500747/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (152670551/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (243701559/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1221398703/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-28220783/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp91 rp92 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt131.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt131.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt131.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt131.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (349289951/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (447040861/2500000000) := imul_nn (349289951/2000000000) (447040861/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (109394987/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (31939599/1250000000) := imul_nn (109394987/5000000000) (31939599/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2051790857/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (34537121/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1002608729/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-77224717/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt132.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt132.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt132.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt132.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (851043689/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (897574487/10000000000) := imul_nn (851043689/10000000000) (897574487/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1447141373/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (149544847/1000000000) := imul_nn (1447141373/10000000000) (149544847/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (1451417273/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3660544167/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (111133161/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (593274801/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt133.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt133.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt133.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt133.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-524314537/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6048007/125000000) := imul_px (-524314537/10000000000) (-6048007/125000000) hp17 hc17 (by norm_num)
  have hi17 : (1545474453/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1589658751/10000000000) := imul_nn (1545474453/10000000000) (1589658751/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2378520009/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3176703607/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1990007097/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2776208353/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt134.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt134.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt134.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt134.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-361167647/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1398766943/10000000000) := imul_px (-361167647/2500000000) (-1398766943/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (342604369/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (72882491/1000000000) := imul_nn (342604369/5000000000) (72882491/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (933849421/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (222242083/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (535043167/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3505033263/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-652836119/10000000000) (-67120427/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (37364849293/10000000000) (48978047813/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-3250508823/1250000000) (-12588902487/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1070794259/1000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (366635011/156250000) := iadd (1070794259/1000000000) (366635011/156250000) (iadd (18356006587/5000000000) (24321222839/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2608622633/2000000000) (24844234107/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-643502201/5000000000) (-96140569/1000000000) hM hI18 (by norm_num)
  have f3 := icmul (3083439321/2500000000) (655942419/500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (35426819/400000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (551899249/400000000) := isub (35426819/400000000) (551899249/400000000) (isub (2800903771/2000000000) (26131238509/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (50268187/1000000000) (265232491/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (9570338547/10000000000) (10184331677/10000000000) hT hi18 (by norm_num)
  have hY := iadd (10073020417/10000000000) (10714796659/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5046824083/2500000000) (-152629963/78125000) hT hr18 (by norm_num)
  have v2 := imul_py (-267615397/10000000000) (-24624689/1000000000) hM hi18 (by norm_num)
  have hYI := isub (-9970524721/5000000000) (-19269019867/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488744108677/2500000000) (-976528258621/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37099952697/10000000000) (19650421143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (68296772353/2500000000) (141214847773/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (317765147/1250000000) (572868657/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (68932302647/2500000000) (285294038831/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2838838547/5000000000) (-5189418741/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-17810444051/1250000000) (-66912569571/5000000000) hw hi18 (by norm_num)
  have hZI := isub (4004608189/312500000) (137294133667/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6627068383/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (2468617029/1250000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2222691139/2000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (3050453367/1250000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6627068383/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2222691139/2000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (81/128) (41/64) (14309/1024) (2693817/16777216) (6627068383/10000000000) (2222691139/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-389191769/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3089208087/5000000000) := imul_px (-389191769/625000000) (-3089208087/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1598570293/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-382663297/2500000000) := imul_px (-1598570293/10000000000) (-382663297/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (235808231/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1910791913/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1598570293/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-382663297/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt141.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt141.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4611455957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4545106797/10000000000) := imul_px (-4611455957/10000000000) (-4545106797/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1775980009/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (371891077/2000000000) := imul_nn (1775980009/10000000000) (371891077/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-838524261/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-723522971/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (44352429/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (328802197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt144.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3564377949/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (56862071/156250000) := imul_nn (3564377949/10000000000) (56862071/156250000) hp4 hc4 (by norm_num)
  have hi4 : (29674149/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (993167061/5000000000) := imul_nn (29674149/156250000) (993167061/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (340731711/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2915649573/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (519138813/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2315136319/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1600974633/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1563921461/5000000000) := imul_px (-1600974633/5000000000) (-1563921461/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-204881987/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-48474553/312500000) := imul_px (-204881987/1250000000) (-48474553/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-238047789/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-212193349/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (109374839/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (763950623/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3097273647/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (315098861/1000000000) := imul_nn (3097273647/10000000000) (315098861/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-90270103/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-185694737/5000000000) := imul_px (-90270103/2000000000) (-185694737/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2621178069/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2938795261/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-13851159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (392561149/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt153.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-641079993/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-299068149/2500000000) := imul_px (-641079993/5000000000) (-299068149/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (79196313/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (521169103/2000000000) := imul_nn (79196313/312500000) (521169103/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1339018083/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (348504533/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2520430857/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (374800833/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-394129013/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1889931917/10000000000) := imul_px (-394129013/2000000000) (-1889931917/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-180990001/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-345466719/2000000000) := imul_px (-180990001/1000000000) (-345466719/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-315813491/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-36852313/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (710530847/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1271073069/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt159.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (431349903/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1804679713/10000000000) := imul_nn (431349903/2500000000) (1804679713/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-852780863/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1625081857/10000000000) := imul_px (-852780863/5000000000) (-1625081857/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (109377263/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1657270461/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-995030879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-88502197/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (335088657/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (875999481/5000000000) := imul_nn (335088657/2000000000) (875999481/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (722447987/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1524330737/10000000000) := imul_nn (722447987/5000000000) (1524330737/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (553843183/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3409269423/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (89973019/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1170321949/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1011008907/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-93259947/1000000000) := imul_px (-1011008907/10000000000) (-93259947/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (58269347/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (965585389/5000000000) := imul_nn (58269347/312500000) (965585389/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (54943969/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2476669953/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2314484199/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3101492727/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2025483189/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1978558573/10000000000) := imul_px (-2025483189/10000000000) (-1978558573/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-270521617/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-199551419/10000000000) := imul_px (-270521617/10000000000) (-199551419/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-267276181/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (24905569/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1021981291/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (725485327/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt171.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-167743157/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-597028503/10000000000) := imul_px (-167743157/2500000000) (-597028503/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1835479557/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1777568093/10000000000) := imul_px (-1835479557/10000000000) (-1777568093/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-938248809/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-98917123/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8339321/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (224874643/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (567434427/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1208123859/10000000000) := imul_nn (567434427/5000000000) (1208123859/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1434860457/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-272969079/2000000000) := imul_px (-1434860457/10000000000) (-272969079/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (39324009/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (69325421/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-153297179/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-12023609/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (343493907/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1760148091/10000000000) := imul_nn (343493907/2000000000) (1760148091/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (122155397/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3767341/200000000) := imul_nn (122155397/10000000000) (3767341/200000000) hp15 hs15 (by norm_num)
  have hS15 : (95704479/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2869354827/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-220844407/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-5210513/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (9899528032753785361/256000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (509039/524288) (528273/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1013/1024) (9617/524288) (by norm_num) hx16
  have hc16r : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1129275849/2000000000) := cos_encl2 _ (1013/1024) (isub (2669450293/5000000000) (1129275849/2000000000) (imul_nn (85815279/156250000) (219724079/400000000) pt180.1 hd16.1 (by norm_num)) (imul_px (-15327727/1000000000) (15327727/1000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264279531/312500000) := sin_encl2 _ (1013/1024) (iadd (412700979/500000000) (264279531/312500000) (imul_nn (1670955879/2000000000) (8356185177/10000000000) pt180.2 hd16.1 (by norm_num)) (imul_px (-20151963/2000000000) (20151963/2000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1129275849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (264279531/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (221103121/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (29869713/312500000) := imul_nn (221103121/2500000000) (29869713/312500000) hp16 hc16 (by norm_num)
  have hi16 : (1367314833/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1431609229/10000000000) := imul_nn (1367314833/10000000000) (1431609229/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (174906379/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3825185643/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (131546399/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1379504099/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp184 rp185 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (5057994122474681479/128000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1904313/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1879/1024) (19783/1048576) (by norm_num) hx17
  have hc17r : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214222013/5000000000) := cos_encl2 _ (1879/1024) (isub (-2793150259/10000000000) (-1214222013/5000000000) (imul_py (-261102949/1000000000) (-522112959/2000000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-182120769/10000000000) (182120769/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9702370693/10000000000) := sin_encl2 _ (1879/1024) (iadd (9602130517/10000000000) (9702370693/10000000000) (imul_nn (9651391607/10000000000) (9653109603/10000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-4926109/1000000000) (4926109/1000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214222013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9702370693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-454818799/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-386775067/10000000000) := imul_px (-454818799/10000000000) (-386775067/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (764659313/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (6319489/40000000) := imul_nn (764659313/5000000000) (6319489/40000000) hp17 hs17 (by norm_num)
  have hS17 : (468736653/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (214900661/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (56012857/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2959376349/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp187 rp188 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (2580018090391224323/64000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (685157/262144) (695195/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (337/128) (5019/262144) (by norm_num) hx18
  have hc18r : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4319265277/5000000000) := cos_encl2 _ (337/128) (isub (-8826655943/10000000000) (-4319265277/5000000000) (imul_py (-1746678719/2000000000) (-4365896451/5000000000) pt186.1 hd18.1 (by norm_num)) (imul_px (-23315587/2500000000) (23315587/2500000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5038331951/10000000000) := sin_encl2 _ (337/128) (iadd (4703020643/10000000000) (5038331951/10000000000) (imul_nn (4870229897/10000000000) (4871122697/10000000000) pt186.2 hd18.1 (by norm_num)) (imul_nx (-83604627/5000000000) (83604627/5000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4319265277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5038331951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1385599313/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-165723379/1250000000) := imul_px (-1385599313/10000000000) (-165723379/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (360894931/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (158182427/2000000000) := imul_nn (360894931/5000000000) (158182427/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (59880247/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (264077943/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1257100643/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (937572121/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1272005/8388608) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (21026238750220828359/512000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (882837/262144) (893035/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6937/2048) (5099/262144) (by norm_num) hx19
  have hc19r : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9650750347/10000000000) := cos_encl2 _ (6937/2048) (isub (-2436794277/2500000000) (-9650750347/10000000000) (imul_py (-1212485151/1250000000) (-9698046247/10000000000) pt189.1 hd19.1 (by norm_num)) (imul_nx (-472959/100000000) (472959/100000000) pt189.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448477871/2000000000) := sin_encl2 _ (6937/2048) (iadd (-1310098429/5000000000) (-448477871/2000000000) (imul_py (-2431523097/10000000000) (-607765779/2500000000) pt189.2 hd19.1 (by norm_num)) (imul_nx (-188673761/10000000000) (188673761/10000000000) pt189.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9650750347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-448477871/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-369502843/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-715054043/5000000000) := imul_px (-369502843/2500000000) (-715054043/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-397313059/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-83072793/2500000000) := imul_px (-397313059/10000000000) (-83072793/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-25996371/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (341257729/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2116888227/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3337888/9765625) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2404821/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2461773/16777216) := rpow_mid 20 (by norm_num) rp193 rp194 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (21392524165442322909/512000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4323171/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8403/2048) (20835/1048576) (by norm_num) hx20
  have hc20r : (-588637619/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5559376179/10000000000) := cos_encl2 _ (8403/2048) (isub (-588637619/1000000000) (-5559376179/10000000000) (imul_py (-2861720551/5000000000) (-5722311267/10000000000) pt192.1 hd20.1 (by norm_num)) (imul_nx (-10183443/625000000) (10183443/625000000) pt192.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8313859141/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8084793083/10000000000) := sin_encl2 _ (8403/2048) (iadd (-8313859141/10000000000) (-8084793083/10000000000) (imul_py (-1640027097/2000000000) (-8198516739/10000000000) pt192.2 hd20.1 (by norm_num)) (imul_nx (-14215457/1250000000) (14215457/1250000000) pt192.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588637619/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5559376179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8313859141/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8084793083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-863726257/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-15937453/200000000) := imul_px (-863726257/10000000000) (-15937453/200000000) hp20 hc20 (by norm_num)
  have hi20 : (-38122449/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-9270897/80000000) := imul_px (-38122449/312500000) (-9270897/80000000) hp20 hs20 (by norm_num)
  have hS20 : (-1383653677/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-14294649/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (896969859/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2259135187/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1164965/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2386017/16777216) := rpow_mid 21 (by norm_num) rp196 rp197 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (21740934727776236821/512000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4994981/1048576) (5037147/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9797/2048) (21083/1048576) (by norm_num) hx21
  have hc21r : (7995687/156250000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (456486253/5000000000) := cos_encl2 _ (9797/2048) (isub (7995687/156250000) (456486253/5000000000) (imul_nn (142455247/2000000000) (712420239/10000000000) pt195.1 hd21.1 (by norm_num)) (imul_nx (-200552267/10000000000) (200552267/10000000000) pt195.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-624307171/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958250257/10000000000) := sin_encl2 _ (9797/2048) (iadd (-624307171/625000000) (-9958250257/10000000000) (imul_py (-9974590589/10000000000) (-2493143601/2500000000) pt195.2 hd21.1 (by norm_num)) (imul_px (-14324147/10000000000) (14324147/10000000000) pt195.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (7995687/156250000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (456486253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-624307171/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958250257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (35532743/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (129840847/10000000000) := imul_nn (35532743/5000000000) (129840847/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1420600437/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1382948519/10000000000) := imul_px (-1420600437/10000000000) (-1382948519/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1312588191/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (3096731/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-261815289/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (219046667/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (-5564439/10000000000) (235855691/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-3655059047/5000000000) (2446391897/2000000000) hT hI21 (by norm_num)
  have e3 := icmul (746187603/5000000000) (2726657787/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-5823307327/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (7715164327/5000000000) := iadd (-5823307327/10000000000) (7715164327/5000000000) (iadd (-7315682533/10000000000) (12703670867/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9162160393/5000000000) (10807939/500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-9839987/312500000) (188179739/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-29832609177/10000000000) (-29041918899/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5264709187/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (30363647541/10000000000) := isub (5264709187/5000000000) (30363647541/10000000000) (isub (-740500021/400000000) (132759591/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-9332311/2000000000) (-24983959/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-19832220261/10000000000) (-964417517/500000000) hT hi21 (by norm_num)
  have hY := iadd (-2484860227/1250000000) (-19313334299/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (99116921/1000000000) (226579569/1250000000) hT hr21 (by norm_num)
  have v2 := imul_nx (243096419/5000000000) (510528283/10000000000) hM hi21 (by norm_num)
  have hYI := isub (480640927/10000000000) (663221857/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951271746159/10000000000) (-60859824419/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (3922668457/1000000000) (41445083619/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-202683821/80000000) (-4325033/3125000) hw hr21 (by norm_num)
  have g2 := imul_px (-5887690391/10000000000) (-5424848533/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-1951448001/625000000) (-19264954133/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (13938317/500000000) (538126477/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (269331212949/10000000000) (27719774953/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-27691898319/1000000000) (-33599135809/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3709458361/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (6323330333/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8767311663/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (14528343923/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3709458361/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8767311663/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (41/64) (83/128) (28591/2048) (2386017/16777216) (3709458361/10000000000) (8767311663/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp198 rp199 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (2474882008185959487/256000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3548257/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1735/512) (5023/1048576) (by norm_num) hx2
  have hc2r : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9684481957/10000000000) := cos_encl2 _ (1735/512) (isub (-9708024793/10000000000) (-9684481957/10000000000) (imul_py (-9696309001/10000000000) (-9696197749/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-732237/625000000) (732237/625000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199626471/5000000000) := sin_encl2 _ (1735/512) (iadd (-2492177583/10000000000) (-1199626471/5000000000) (imul_py (-1222864647/5000000000) (-2445701231/10000000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-46448289/10000000000) (46448289/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9708024793/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9684481957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492177583/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1199626471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6193438709/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6145049387/10000000000) := imul_px (-6193438709/10000000000) (-6145049387/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-794968567/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1522386833/10000000000) := imul_px (-794968567/5000000000) (-1522386833/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3806561291/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3854950613/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-794968567/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1522386833/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp200 rp201 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (3922595176686159049/256000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2890153/1048576) (2905687/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1415/512) (7767/1048576) (by norm_num) hx3
  have hc3r : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4633375933/5000000000) := cos_encl2 _ (1415/512) (isub (-9321670229/10000000000) (-4633375933/5000000000) (imul_py (-1858867707/2000000000) (-232352089/250000000) pt141.1 hd3.1 (by norm_num)) (imul_px (-13665847/5000000000) (13665847/5000000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879366307/5000000000) := sin_encl2 _ (1415/512) (iadd (3620941553/10000000000) (1879366307/5000000000) (imul_nn (368978647/1000000000) (3689887697/10000000000) pt141.2 hd3.1 (by norm_num)) (imul_nx (-68844917/10000000000) (68844917/10000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9321670229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4633375933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3620941553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1879366307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4572045641/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-901252677/2000000000) := imul_px (-4572045641/10000000000) (-901252677/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (44020053/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1843564151/10000000000) := imul_nn (44020053/250000000) (1843564151/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-15309687/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-162828193/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (85432493/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (160588659/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp202 rp203 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (4949764016375239539/256000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (528273/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1013/2048) (9617/1048576) (by norm_num) hx4
  have hc4r : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1768997363/2000000000) := cos_encl2 _ (1013/2048) (isub (8757541623/10000000000) (1768997363/2000000000) (imul_nn (2200269783/2500000000) (4400724653/5000000000) pt144.1 hd4.1 (by norm_num)) (imul_px (-43537509/10000000000) (43537509/10000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413886523/5000000000) := sin_encl2 _ (1013/2048) (iadd (933225731/2000000000) (2413886523/5000000000) (imul_nn (296678189/625000000) (4747050677/10000000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-80722369/10000000000) (80722369/10000000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8757541623/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1768997363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (933225731/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2413886523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3525982963/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3599971363/10000000000) := imul_nn (3525982963/10000000000) (3599971363/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1878688203/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1964937323/10000000000) := imul_nn (1878688203/10000000000) (1964937323/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2760498613/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2948658591/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2049553189/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2286114641/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp204 rp205 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (11492996132685245547/512000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3794899/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3695/1024) (11219/1048576) (by norm_num) hx5
  have hc5r : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776288363/2000000000) := cos_encl2 _ (3695/1024) (isub (-8978254131/10000000000) (-1776288363/2000000000) (imul_py (-8930103541/10000000000) (-1785918481/2000000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-4815059/1000000000) (4815059/1000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202278991/5000000000) := sin_encl2 _ (3695/1024) (iadd (-459590679/1000000000) (-2202278991/5000000000) (imul_py (-4500361181/10000000000) (-4500103591/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-95545609/10000000000) (95545609/10000000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8978254131/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776288363/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-459590679/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2202278991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3161940707/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3088760211/10000000000) := imul_px (-3161940707/10000000000) (-3088760211/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1618575789/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-61272139/400000000) := imul_px (-1618575789/10000000000) (-61272139/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-200721047/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-7005081/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2154887/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (377155583/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp206 rp207 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (12794954369750871061/512000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201211/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1575/256) (389/32768) (by norm_num) hx6
  have hc6r : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482503211/2500000000) := cos_encl2 _ (1575/256) (isub (1237292187/1250000000) (2482503211/2500000000) (imul_nn (9913825859/10000000000) (9914524481/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-15488363/10000000000) (15488363/10000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186894921/10000000000) := sin_encl2 _ (1575/256) (iadd (-711192099/5000000000) (-1186894921/10000000000) (imul_py (-1304685527/10000000000) (-163074199/1250000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-117698671/10000000000) (117698671/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1237292187/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2482503211/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-711192099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186894921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (381777493/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (776797023/2500000000) := imul_nn (381777493/1250000000) (776797023/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-55634561/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-366226969/10000000000) := imul_px (-55634561/1250000000) (-366226969/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (53055557/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (370885809/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-881193/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (388084197/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp208 rp209 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (13895744374397320439/512000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104487/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4137/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224969891/10000000000) := cos_encl2 _ (4137/2048) (isub (-1114995143/2500000000) (-4224969891/10000000000) (imul_py (-4342659397/10000000000) (-2171145533/5000000000) pt153.1 hd7.1 (by norm_num)) (imul_px (-4692847/400000000) (4692847/400000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (906440733/1000000000) := sin_encl2 _ (4137/2048) (iadd (4475261427/5000000000) (906440733/1000000000) (imul_nn (2251770771/2500000000) (90078471/100000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-5656023/1000000000) (5656023/1000000000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1114995143/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4224969891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475261427/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (906440733/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-78925979/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-294555961/2500000000) := imul_px (-78925979/625000000) (-294555961/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1248023029/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2566530363/10000000000) := imul_nn (1248023029/5000000000) (2566530363/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (694981093/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (447215657/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (248194697/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (18466341/62500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp210 rp211 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (14849292049129032041/512000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4057359/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7953/2048) (14577/1048576) (by norm_num) hx8
  have hc8r : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-454908243/625000000) := cos_encl2 _ (7953/2048) (isub (-1493413979/2000000000) (-454908243/625000000) (imul_py (-3686578561/5000000000) (-7372444661/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-93912773/10000000000) (93912773/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663082747/2500000000) := sin_encl2 _ (7953/2048) (iadd (-1714495689/2500000000) (-1663082747/2500000000) (imul_py (-337774163/500000000) (-1688707621/2500000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-12812437/1250000000) (12812437/1250000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1493413979/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-454908243/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714495689/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1663082747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1938889619/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-464869187/2500000000) := imul_px (-1938889619/10000000000) (-464869187/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-13911991/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-339899721/2000000000) := imul_px (-13911991/78125000) (-339899721/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-548927433/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1765353/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (350606061/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (251023191/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp212 rp213 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (3922595176687815761/128000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5779965/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11319/2048) (15363/1048576) (by norm_num) hx9
  have hc9r : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7374141259/10000000000) := cos_encl2 _ (11319/2048) (isub (1793067397/2500000000) (7374141259/10000000000) (imul_nn (1818203771/2500000000) (7273595763/10000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-12568187/1250000000) (12568187/1250000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377630637/5000000000) := sin_encl2 _ (11319/2048) (iadd (-6969133083/10000000000) (-3377630637/5000000000) (imul_py (-343128273/500000000) (-6861828897/10000000000) pt159.2 hd9.1 (by norm_num)) (imul_px (-106567623/10000000000) (106567623/10000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1793067397/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7374141259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6969133083/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377630637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1696034597/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (886982571/5000000000) := imul_nn (1696034597/10000000000) (886982571/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-419133521/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-99839011/625000000) := imul_px (-419133521/2500000000) (-99839011/625000000) hp9 hs9 (by norm_num)
  have hS9 : (286776791/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (851675511/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-487660981/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-342308221/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp214 rp215 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (1644276014906379851/51200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (45779/65536) (47789/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (731/1024) (1005/65536) (by norm_num) hx10
  have hc10r : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (47867267/62500000) := cos_encl2 _ (731/1024) (isub (7457057513/10000000000) (47867267/62500000) (imul_nn (7557465751/10000000000) (3779177241/5000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-50204119/5000000000) (50204119/5000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3331762083/5000000000) := sin_encl2 _ (731/1024) (iadd (1607734573/2500000000) (3331762083/5000000000) (imul_nn (3273423143/5000000000) (1636904043/2500000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-57953997/5000000000) (57953997/5000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7457057513/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (47867267/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1607734573/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3331762083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (822786607/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1720764467/10000000000) := imul_nn (822786607/5000000000) (1720764467/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1419136137/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1497155093/10000000000) := imul_nn (1419136137/10000000000) (1497155093/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1396340189/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3424115489/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (17752567/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (144355859/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp216 rp217 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (8561685071523238097/256000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126633/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2093/1024) (16599/1048576) (by norm_num) hx11
  have hc11r : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415435591/10000000000) := cos_encl2 _ (2093/1024) (isub (-587228109/1250000000) (-4415435591/10000000000) (imul_py (-4450113/9765625) (-4556344751/10000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-3522729/250000000) (3522729/250000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794702707/2000000000) := sin_encl2 _ (2093/1024) (iadd (8828125919/10000000000) (1794702707/2000000000) (imul_nn (8900262077/10000000000) (8901377377/10000000000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-36068079/5000000000) (36068079/5000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-587228109/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415435591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8828125919/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1794702707/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-992245291/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-915291143/10000000000) := imul_px (-992245291/10000000000) (-915291143/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (457503303/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (947664801/5000000000) := imul_nn (457503303/2500000000) (947664801/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1800435087/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1254412173/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2273827387/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1525088237/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp218 rp219 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (17744718386129416883/512000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3433959/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6673/2048) (17383/1048576) (by norm_num) hx12
  have hc12r : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911304919/10000000000) := cos_encl2 _ (6673/2048) (isub (-9951276989/10000000000) (-9911304919/10000000000) (imul_py (-9931973333/10000000000) (-397224343/400000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-2412957/1250000000) (2412957/1250000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499812083/5000000000) := sin_encl2 _ (6673/2048) (iadd (-1329083133/10000000000) (-499812083/5000000000) (imul_py (-1164433653/10000000000) (-582136823/5000000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-4116237/250000000) (4116237/250000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9951276989/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9911304919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1329083133/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-499812083/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-993270511/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-60641199/312500000) := imul_px (-993270511/5000000000) (-60641199/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-265320539/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-195714799/10000000000) := imul_px (-265320539/10000000000) (-195714799/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-37221187/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (284152989/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (62765839/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (114178467/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp220 rp221 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (18316303361626137459/512000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1142443/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (35/8) (4437/262144) (by norm_num) hx13
  have hc13r : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-315005419/1000000000) := cos_encl2 _ (35/8) (isub (-346995979/1000000000) (-315005419/1000000000) (imul_py (-3310244073/10000000000) (-3309769907/10000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-159715717/10000000000) (159715717/10000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4689420847/5000000000) := sin_encl2 _ (35/8) (iadd (-9492250493/10000000000) (-4689420847/5000000000) (imul_py (-2359055481/2500000000) (-9434870263/10000000000) pt171.2 hd13.1 (by norm_num)) (imul_nx (-56028569/10000000000) (56028569/10000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-346995979/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-315005419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9492250493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4689420847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-328830559/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-292591899/5000000000) := imul_px (-328830559/5000000000) (-292591899/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1799065247/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1742302157/10000000000) := imul_px (-1799065247/10000000000) (-1742302157/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-843767053/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-843891/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (209441601/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (556079759/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp222 rp223 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (235568854884698239/6400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2826805/524288) (2845131/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5539/1024) (9163/524288) (by norm_num) hx14
  have hc14r : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65516301/100000000) := cos_encl2 _ (5539/1024) (isub (6282585207/10000000000) (65516301/100000000) (imul_nn (3208308797/5000000000) (6417597713/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-134032387/10000000000) (134032387/10000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7555725453/10000000000) := sin_encl2 _ (5539/1024) (iadd (-7781217867/10000000000) (-7555725453/10000000000) (imul_py (-7669057283/10000000000) (-7667886037/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-14020073/1250000000) (14020073/1250000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6282585207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (65516301/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7781217867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7555725453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1111710053/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (591735167/5000000000) := imul_nn (1111710053/10000000000) (591735167/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-702790021/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-668496779/5000000000) := imul_px (-702790021/5000000000) (-668496779/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (267943/10000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (583296257/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1196138441/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-5620851/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (19338186486064176211/512000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74217/1048576) (112151/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (91/1024) (18967/1048576) (by norm_num) hx15
  have hc15r : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988296273/5000000000) := cos_encl2 _ (91/1024) (isub (4971428079/5000000000) (4988296273/5000000000) (imul_nn (9958909609/10000000000) (1992107819/2000000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-16053451/10000000000) (16053451/10000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1067672267/10000000000) := sin_encl2 _ (91/1024) (iadd (707187823/10000000000) (1067672267/10000000000) (imul_nn (887357449/10000000000) (887502641/10000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-90084813/5000000000) (90084813/5000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4971428079/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4988296273/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (707187823/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1067672267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (84075791/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1723299931/10000000000) := imul_nn (84075791/500000000) (1723299931/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (119598181/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (46105911/2500000000) := imul_nn (119598181/10000000000) (46105911/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (97472941/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (577978489/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-53827013/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-10102599/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp226 rp227 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (9899528032753785361/256000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (509039/524288) (528273/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1013/1024) (9617/524288) (by norm_num) hx16
  have hc16r : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1129275849/2000000000) := cos_encl2 _ (1013/1024) (isub (2669450293/5000000000) (1129275849/2000000000) (imul_nn (85815279/156250000) (219724079/400000000) pt180.1 hd16.1 (by norm_num)) (imul_px (-15327727/1000000000) (15327727/1000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264279531/312500000) := sin_encl2 _ (1013/1024) (iadd (412700979/500000000) (264279531/312500000) (imul_nn (1670955879/2000000000) (8356185177/10000000000) pt180.2 hd16.1 (by norm_num)) (imul_px (-20151963/2000000000) (20151963/2000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2669450293/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1129275849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (412700979/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (264279531/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (865461333/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (935349367/10000000000) := imul_nn (865461333/10000000000) (935349367/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1338016073/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (700466423/5000000000) := imul_nn (1338016073/10000000000) (700466423/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2814920153/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (956310453/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (261475813/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (27210449/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1336045/8388608) := rpow_mid 17 (by norm_num) rp228 rp229 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (5057994122474681479/128000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1904313/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1879/1024) (19783/1048576) (by norm_num) hx17
  have hc17r : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214222013/5000000000) := cos_encl2 _ (1879/1024) (isub (-2793150259/10000000000) (-1214222013/5000000000) (imul_py (-261102949/1000000000) (-522112959/2000000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-182120769/10000000000) (182120769/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9702370693/10000000000) := sin_encl2 _ (1879/1024) (iadd (9602130517/10000000000) (9702370693/10000000000) (imul_nn (9651391607/10000000000) (9653109603/10000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-4926109/1000000000) (4926109/1000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2793150259/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214222013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602130517/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9702370693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-22243109/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-378307973/10000000000) := imul_px (-22243109/500000000) (-378307973/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (747919759/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (772643319/5000000000) := imul_nn (747919759/5000000000) (772643319/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2370057973/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3446933839/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1757315331/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (45403267/156250000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1287433/8388608) := rpow_mid 18 (by norm_num) rp230 rp231 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (2580018090391224323/64000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (685157/262144) (695195/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (337/128) (5019/262144) (by norm_num) hx18
  have hc18r : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4319265277/5000000000) := cos_encl2 _ (337/128) (isub (-8826655943/10000000000) (-4319265277/5000000000) (imul_py (-1746678719/2000000000) (-4365896451/5000000000) pt186.1 hd18.1 (by norm_num)) (imul_px (-23315587/2500000000) (23315587/2500000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5038331951/10000000000) := sin_encl2 _ (337/128) (iadd (4703020643/10000000000) (5038331951/10000000000) (imul_nn (4870229897/10000000000) (4871122697/10000000000) pt186.2 hd18.1 (by norm_num)) (imul_nx (-83604627/5000000000) (83604627/5000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8826655943/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4319265277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4703020643/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5038331951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1354661959/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-6480923/50000000) := imul_px (-1354661959/10000000000) (-6480923/50000000) hp18 hc18 (by norm_num)
  have hi18 : (705673597/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (96656603/1250000000) := imul_nn (705673597/10000000000) (96656603/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (507698007/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2150749239/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (19242101/78125000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (459882739/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2486157/16777216) := rpow_mid 19 (by norm_num) rp232 rp233 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (21026238750220828359/512000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (882837/262144) (893035/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6937/2048) (5099/262144) (by norm_num) hx19
  have hc19r : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9650750347/10000000000) := cos_encl2 _ (6937/2048) (isub (-2436794277/2500000000) (-9650750347/10000000000) (imul_py (-1212485151/1250000000) (-9698046247/10000000000) pt189.1 hd19.1 (by norm_num)) (imul_nx (-472959/100000000) (472959/100000000) pt189.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448477871/2000000000) := sin_encl2 _ (6937/2048) (iadd (-1310098429/5000000000) (-448477871/2000000000) (imul_py (-2431523097/10000000000) (-607765779/2500000000) pt189.2 hd19.1 (by norm_num)) (imul_nx (-188673761/10000000000) (188673761/10000000000) pt189.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2436794277/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9650750347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310098429/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-448477871/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-361100027/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-698793167/5000000000) := imul_px (-361100027/2500000000) (-698793167/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-77655563/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-324734617/10000000000) := imul_px (-77655563/2000000000) (-324734617/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-214502047/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (150632581/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2074711113/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (670865459/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-132391917/5000000000) (18852719/1250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (7234136747/2500000000) (9365583173/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-6860900513/2500000000) (-13277070173/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (614080551/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (20424597271/10000000000) := iadd (614080551/5000000000) (20424597271/10000000000) (iadd (14335881577/5000000000) (46978737617/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5989089869/10000000000) (10514492489/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-117925569/1000000000) (-142636389/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1475455697/2000000000) (-6169957723/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (894049799/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2383878333/1250000000) := isub (894049799/10000000000) (2383878333/1250000000) (isub (-1318976981/2500000000) (11693748179/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (240210151/5000000000) (507796913/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-67756659/125000000) (-113228999/250000000) hT hi19 (by norm_num)
  have hY := iadd (-2470056209/5000000000) (-4021363047/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-504111859/250000000) (-9746253917/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (27906881/2500000000) (1706299/125000000) hM hi19 (by norm_num)
  have hYI := isub (-507524457/250000000) (-9802067679/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2439060691/12500000) (-1947491188049/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5175743103/1250000000) (43626403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (272178707/10000000) (7045959051/250000000) hw hr19 (by norm_num)
  have g2 := imul_px (-67756659/400000000) (-1344594363/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (10819391621/400000000) (280493767677/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3150699119/5000000000) (-5786838263/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (31620890253/5000000000) (75762652461/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-82064050699/10000000000) (-69028618769/10000000000) g3 g4 (by norm_num)
  have hPR2 : (177007177/400000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (3015611163/1250000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10336187431/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (5783751741/2000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (177007177/400000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10336187431/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (83/128) (21/32) (28591/2048) (2486157/16777216) (177007177/400000000) (10336187431/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-388296873/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-617108731/1000000000) := imul_px (-388296873/625000000) (-617108731/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1626923353/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-317393237/2000000000) := imul_px (-1626923353/10000000000) (-317393237/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (236703127/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (382891269/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1626923353/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-317393237/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4623788313/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4571329699/10000000000) := imul_px (-4623788313/10000000000) (-4571329699/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2790287/16000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1792827957/10000000000) := imul_nn (2790287/16000000) (1792827957/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-836538281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-742417009/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (58503011/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51465443/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (709278909/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (900846387/2500000000) := imul_nn (709278909/2000000000) (900846387/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (49114469/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (40378003/200000000) := imul_nn (49114469/250000000) (40378003/200000000) hp4 hs4 (by norm_num)
  have hS4 : (338732033/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2860968539/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1040792391/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1112380961/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1584214329/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1555391299/5000000000) := imul_px (-1584214329/5000000000) (-1555391299/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-33439083/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-202081769/1250000000) := imul_px (-33439083/200000000) (-202081769/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-229286197/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-249814059/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (51203829/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (60810777/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3106818461/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (78876353/250000000) := imul_nn (3106818461/10000000000) (78876353/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-75577157/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-334667993/10000000000) := imul_px (-75577157/2000000000) (-334667993/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2648246067/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2905240061/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (31744847/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (273439777/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt103.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1315479257/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-315671809/2500000000) := imul_px (-1315479257/10000000000) (-315671809/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1258812231/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2573171849/10000000000) := imul_nn (1258812231/5000000000) (2573171849/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (133276681/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (65702113/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2549369309/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1423305813/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1921832271/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-932674681/5000000000) := imul_px (-1921832271/10000000000) (-932674681/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-917966011/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-444906671/2500000000) := imul_px (-917966011/5000000000) (-444906671/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-589065461/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-222796537/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (713437287/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (533492471/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (110859917/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (457141389/2500000000) := imul_nn (110859917/625000000) (457141389/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-206660379/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1598919361/10000000000) := imul_px (-206660379/1250000000) (-1598919361/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1184693211/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1605769019/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-187969149/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-531934419/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (51638697/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (26655057/156250000) := imul_nn (51638697/312500000) (26655057/156250000) hp10 hc10 (by norm_num)
  have hi10 : (374240353/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (310003117/2000000000) := imul_nn (374240353/2500000000) (310003117/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (567426303/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3311692667/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (557115667/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (509040583/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-13019581/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-992102329/10000000000) := imul_px (-13019581/125000000) (-992102329/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (924150647/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (949977859/5000000000) := imul_nn (924150647/5000000000) (949977859/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (359113007/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1159795169/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2405416961/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (729509221/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2017522661/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1974040743/10000000000) := imul_px (-2017522661/10000000000) (-1974040743/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-151438377/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-132251713/5000000000) := imul_px (-151438377/5000000000) (-132251713/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-110978813/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (69109919/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2102540207/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1326766729/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-152289429/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-283235929/5000000000) := imul_px (-152289429/2500000000) (-283235929/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1845339073/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-449699711/2500000000) := imul_px (-1845339073/10000000000) (-449699711/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-415557671/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-220922263/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (128600567/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (427367307/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (236537437/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (246367289/2000000000) := imul_nn (236537437/2000000000) (246367289/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-696934029/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1344238173/10000000000) := imul_px (-696934029/5000000000) (-1344238173/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (351571843/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (505457091/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-284166731/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-489503559/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (42850091/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (54825781/312500000) := imul_nn (42850091/250000000) (54825781/312500000) hp15 hc15 (by norm_num)
  have hi15 : (91484007/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (218822569/10000000000) := imul_nn (91484007/5000000000) (218822569/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2065575483/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1382669587/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-95369891/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-27068099/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (171767649/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (452020149/5000000000) := imul_nn (171767649/2000000000) (452020149/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (700279877/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1447603037/10000000000) := imul_nn (700279877/5000000000) (1447603037/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (91387929/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (229336217/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (111715211/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1176922047/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-82417703/625000000) (-1028114201/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (155959453/250000000) (16438118503/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (171767649/125000000) (452020149/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2332638349/1250000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (2987464907/1000000000) := iadd (2332638349/1250000000) (2987464907/1000000000) (iadd (614961859/1250000000) (7705002151/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (637908271/156250000) (12812593397/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-422956361/10000000000) (-31419903/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (700279877/312500000) (1447603037/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17821580267/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5852874777/2000000000) := isub (17821580267/10000000000) (5852874777/2000000000) (isub (40983228859/10000000000) (51673329949/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-324889483/10000000000) (-7548383/250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (19552443323/10000000000) (20218730993/10000000000) hT hi16 (by norm_num)
  have hY := iadd (240344423/125000000) (19916795673/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5994883853/5000000000) (6313383961/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-260116171/5000000000) (-15387009/312500000) hM hi16 (by norm_num)
  have hYI := isub (6241075997/5000000000) (1643375033/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488278167397/2500000000) (-1951193621157/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (39263763427/10000000000) (5183081627/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-35313851197/2000000000) (-41893992631/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1374781171/2500000000) (1500608941/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-171070131301/10000000000) (-4039338369/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3372122167/10000000000) (3748571727/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-28273318321/1000000000) (-54655265161/2000000000) hw hi16 (by norm_num)
  have hZI := isub (69162111993/2500000000) (286481754937/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7811718687/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (4854835831/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3172239367/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12257695181/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7811718687/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3172239367/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (41/64) (83/128) (57209/4096) (1420041/8388608) (7811718687/10000000000) (3172239367/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_H_c99
end EM

#print axioms EM.RB2_H_c99.tile0
#print axioms EM.RB2_H_c99.tile1
#print axioms EM.RB2_H_c99.tile2
#print axioms EM.RB2_H_c99.tile3
#print axioms EM.RB2_H_c99.tile4
#print axioms EM.RB2_H_c99.tile5
#print axioms EM.RB2_H_c99.tile6
#print axioms EM.RB2_H_c99.tile7
#print axioms EM.RB2_H_c99.tile8
#print axioms EM.RB2_H_c99.tile9
