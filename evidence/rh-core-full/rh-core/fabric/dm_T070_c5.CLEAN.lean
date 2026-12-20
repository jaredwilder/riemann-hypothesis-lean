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

/-! ## DMSL rh_boxes: generic N-term Euler–Maclaurin box machinery (oracle/dmsl/rh_boxes.py) -/

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t
def critN (N : ℕ) (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 < σ^2*(PRe N σ t^2 + PIm N σ t^2)
def ZC (σ t : ℝ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ critN N σ t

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

theorem zeta_ne_zero_crit (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hC : critN N s.re s.im) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt N hN s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set P : ℂ := (s-1) * S + (N:ℂ) * (N:ℂ)^(-s) with hP
  have hX : S + (N : ℂ) ^ (1 - s) / (s - 1) = P / (s-1) := by
    rw [hP, Complex.cpow_sub _ _ hNe, Complex.cpow_one, Complex.cpow_neg]
    field_simp
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw := ncpow_eq N hN0 s
  have hPre : P.re = PRe N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PRe; ring
  have hPim : P.im = PIm N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PIm; ring
  rw [hX, norm_div]
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have hQ : ‖P‖^2 = PRe N s.re s.im ^2 + PIm N s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have : (‖s‖ * (N:ℝ) ^ (-s.re) * ‖s - 1‖)^2
      = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((N:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold critN at hC
  linarith

theorem rr_neg (n : ℕ) (σ t : ℝ) : rr n σ (-t) = rr n σ t := by
  unfold rr; rw [neg_mul, Real.cos_neg]
theorem ii_neg (n : ℕ) (σ t : ℝ) : ii n σ (-t) = -ii n σ t := by
  unfold ii; rw [neg_mul, Real.sin_neg]; ring
theorem SR_neg (N : ℕ) (σ t : ℝ) : SR N σ (-t) = SR N σ t := by
  unfold SR; exact Finset.sum_congr rfl (fun k _ => rr_neg _ _ _)
theorem SI_neg (N : ℕ) (σ t : ℝ) : SI N σ (-t) = -SI N σ t := by
  unfold SI; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => ii_neg _ _ _)
theorem crit_neg {N : ℕ} {σ t : ℝ} (h : critN N σ t) : critN N σ (-t) := by
  unfold critN PRe PIm at *
  rw [SR_neg, SI_neg, rr_neg, ii_neg]
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h (by ring))

theorem zeta_of_ZC (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (h : ZC s.re |s.im|) :
    riemannZeta s ≠ 0 := by
  obtain ⟨N, hN, hC⟩ := h
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  apply zeta_ne_zero_crit N hN s h0 hs1
  rcases abs_cases s.im with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hC; exact hC
  · rw [he] at hC; have := crit_neg hC; rwa [neg_neg] at this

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

theorem crit_of_bounds (N : ℕ) (σ t a b t1 r1 dR dI : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b)
    (hb : b ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ t1) (hr : (N:ℝ)^(-σ) ≤ r1)
    (hR : dR^2 ≤ PRe N σ t ^ 2) (hI : dI^2 ≤ PIm N σ t ^ 2)
    (hnum : r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) < a^2*(dR^2+dI^2)) : critN N σ t := by
  unfold critN
  have hr0 : 0 ≤ (N:ℝ)^(-σ) := by positivity
  have hrr : ((N:ℝ)^(-σ))^2 ≤ r1^2 := pow_le_pow_left₀ hr0 hr 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht ht1 2
  have hs3 : (σ-1)^2 ≤ (1-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)]
  have hA : (σ^2+t^2)*((σ-1)^2+t^2) ≤ (b^2+t1^2)*((1-a)^2+t1^2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 ≤ r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) := by
    calc _ ≤ ((b^2+t1^2)*((1-a)^2+t1^2)) * r1^2 := mul_le_mul hA hrr (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : a^2 ≤ σ^2 := pow_le_pow_left₀ ha.le h1 2
  have hR2 : a^2*(dR^2+dI^2) ≤ σ^2*(PRe N σ t^2 + PIm N σ t^2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

-- @@PRELUDE_END

namespace RB_T070_c5
open EM

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((4645348871/5000000000) ≤ Real.cos (97/256) ∧ Real.cos (97/256) ≤ (9290697743/10000000000)) ∧ ((462380651/1250000000) ≤ Real.sin (97/256) ∧ Real.sin (97/256) ≤ (3699045209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((206251157/250000000) ≤ Real.cos (615/1024) ∧ Real.cos (615/1024) ≤ (8250046281/10000000000)) ∧ ((1130251943/2000000000) ≤ Real.sin (615/1024) ∧ Real.sin (615/1024) ≤ (1412814929/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((7260055919/10000000000) ≤ Real.cos (1553/2048) ∧ Real.cos (1553/2048) ≤ (90750699/125000000)) ∧ ((6876887961/10000000000) ≤ Real.sin (1553/2048) ∧ Real.sin (1553/2048) ≤ (3438443981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp9 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp10 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp12 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt13 : ((9203368553/10000000000) ≤ Real.cos (823/2048) ∧ Real.cos (823/2048) ≤ (4601684277/5000000000)) ∧ ((977816677/2500000000) ≤ Real.sin (823/2048) ∧ Real.sin (823/2048) ≤ (3911266709/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((8040509839/10000000000) ≤ Real.cos (163/256) ∧ Real.cos (163/256) ≤ (100506373/125000000)) ∧ ((743200443/1250000000) ≤ Real.sin (163/256) ∧ Real.sin (163/256) ≤ (1189120709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((493498059/625000000) ≤ Real.cos (1353/2048) ∧ Real.cos (1353/2048) ≤ (1579193789/2000000000)) ∧ ((383516187/625000000) ≤ Real.sin (1353/2048) ∧ Real.sin (1353/2048) ≤ (6136258993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((1146809373/1250000000) ≤ Real.cos (419/1024) ∧ Real.cos (419/1024) ≤ (1834894997/2000000000)) ∧ ((1989284341/5000000000) ≤ Real.sin (419/1024) ∧ Real.sin (419/1024) ≤ (3978568683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((497958401/625000000) ≤ Real.cos (1329/2048) ∧ Real.cos (1329/2048) ≤ (7967334417/10000000000)) ∧ ((1208661777/2000000000) ≤ Real.sin (1329/2048) ∧ Real.sin (1329/2048) ≤ (3021654443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6388771151/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3304796381/5000000000) := imul_nn (6388771151/10000000000) (3304796381/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1230386073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2716276943/10000000000) := imul_nn (1230386073/5000000000) (2716276943/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16388771151/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8304796381/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1230386073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2716276943/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4524608353/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (968457959/2000000000) := imul_nn (4524608353/10000000000) (968457959/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (190006573/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3378264237/10000000000) := imul_nn (190006573/625000000) (3378264237/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1307086219/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21451882557/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2750438657/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (304727059/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (381579/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (413557/524288) := imul_nn (381579/524288) (413557/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1553/2048) (15989/524288) (by norm_num) hx4
  have hc4 : (1409391631/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7469777603/10000000000) := cos_encl2 _ (1553/2048) (isub (1409391631/2000000000) (7469777603/10000000000) (imul_nn (3628339919/5000000000) (90750699/125000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-209721683/10000000000) (209721683/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (332614153/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1774573741/2500000000) := sin_encl2 _ (1553/2048) (iadd (332614153/500000000) (1774573741/2500000000) (imul_nn (3436845031/5000000000) (3438443981/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-110703501/5000000000) (110703501/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (421761757/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (933722423/2500000000) := imul_nn (421761757/1250000000) (933722423/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (3185123033/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3549148329/10000000000) := imul_nn (3185123033/10000000000) (3549148329/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (607186839/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (25186772249/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8686000347/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9643689509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-100747089/80000000) (-11384753231/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2280075091/5000000000) (5484848409/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (421761757/312500000) (933722423/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5463140281/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4519826973/5000000000) := iadd (5463140281/10000000000) (4519826973/5000000000) (iadd (-8033235943/10000000000) (-2949952411/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12750923619/10000000000) (14324976717/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-964368951/2000000000) (-2035781331/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3185123033/2500000000) (3549148329/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (525178593/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (320316467/500000000) := isub (525178593/2000000000) (320316467/500000000) (isub (16822486281/10000000000) (598338171/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5463140281/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (525178593/2000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (91/160) (4194305/8388608) (5463140281/10000000000) (525178593/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp9 rp10 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1250374541/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3233981341/5000000000) := imul_nn (1250374541/2000000000) (3233981341/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (301005347/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1329036337/5000000000) := imul_nn (301005347/1250000000) (1329036337/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3250374541/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8233981341/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (301005347/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1329036337/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp11 rp12 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2185953721/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4678867383/10000000000) := imul_nn (2185953721/5000000000) (4678867383/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2937504723/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (652850243/2000000000) := imul_nn (2937504723/10000000000) (652850243/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (20623780147/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4229366013/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5345547499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5922323889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9912576593/10000000000) (-4511451907/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (701603109/2500000000) (210520107/625000000) hT hI3 (by norm_num)
  have e3 := icmul (6557861163/5000000000) (14036602149/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6009558169/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8382020047/10000000000) := iadd (6009558169/10000000000) (8382020047/10000000000) (iadd (-7106164157/10000000000) (-2827291051/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10827484577/10000000000) (30068149/25000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2776089323/10000000000) (-233867703/1000000000) hM hI3 (by norm_num)
  have f3 := icmul (8812514169/10000000000) (1958550729/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1686703981/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2995417377/5000000000) := isub (1686703981/5000000000) (2995417377/5000000000) (isub (13166161607/10000000000) (14803348923/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6009558169/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1686703981/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (91/160) (9359429/16777216) (6009558169/10000000000) (1686703981/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (91/160) ≤ t) (h4 : t ≤ (189/320)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (189/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (413377/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429375/1048576) := imul_nn (413377/1048576) (429375/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (823/2048) (7999/1048576) (by norm_num) hx2
  have hc2 : (9173263899/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9233205421/10000000000) := cos_encl2 _ (823/2048) (isub (9173263899/10000000000) (9233205421/10000000000) (imul_nn (4601550383/5000000000) (4601684277/5000000000) pt13.1 hd2.1 (by norm_num)) (imul_px (-29836867/10000000000) (29836867/10000000000) pt13.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (76818911/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1990737031/5000000000) := sin_encl2 _ (823/2048) (iadd (76818911/200000000) (1990737031/5000000000) (imul_nn (3911152903/10000000000) (3911266709/10000000000) pt13.2 hd2.1 (by norm_num)) (imul_px (-70207353/10000000000) (70207353/10000000000) pt13.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6347483909/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1305772741/2000000000) := imul_nn (6347483909/10000000000) (1305772741/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2657760677/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2815327973/10000000000) := imul_nn (2657760677/10000000000) (2815327973/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16347483909/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3305772741/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2657760677/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2815327973/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (163727/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (170097/262144) := imul_nn (163727/262144) (170097/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (163/256) (3185/262144) (by norm_num) hx3
  have hc3 : (3983839209/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112747799/10000000000) := cos_encl2 _ (163/256) (isub (3983839209/5000000000) (8112747799/10000000000) (imul_nn (8039916377/10000000000) (100506373/125000000) pt14.1 hd3.1 (by norm_num)) (imul_px (-72237959/10000000000) (72237959/10000000000) pt14.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5847474031/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6043294219/10000000000) := sin_encl2 _ (163/256) (iadd (5847474031/10000000000) (6043294219/10000000000) (imul_nn (1189032941/2000000000) (1189120709/2000000000) pt14.2 hd3.1 (by norm_num)) (imul_px (-48845337/5000000000) (48845337/5000000000) pt14.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2222445029/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4683898493/10000000000) := imul_nn (2222445029/5000000000) (4683898493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (652420387/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3489098563/10000000000) := imul_nn (652420387/2000000000) (3489098563/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20792373967/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10606381099/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1479965653/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (788053317/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10606381099/10000000000) (-9746425297/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (168346093/500000000) (3723551923/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6667335087/5000000000) (14051695479/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1219042187/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1605764421/2000000000) := iadd (1219042187/2000000000) (1605764421/2000000000) (iadd (-7239459239/10000000000) (-3011436687/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11825662693/10000000000) (6264393837/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-788053317/2500000000) (-2774935599/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1957261161/2000000000) (10467295689/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4133302603/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5894695137/10000000000) := isub (4133302603/10000000000) (5894695137/10000000000) (isub (3650149573/2500000000) (7840500471/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1219042187/2000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4133302603/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (189/320) (9686333/16777216) (1219042187/2000000000) (4133302603/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/320) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/320) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (107319/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111305/262144) := imul_nn (107319/262144) (111305/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (427/1024) (1993/262144) (by norm_num) hx2
  have hc2 : (227801417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4586952291/5000000000) := cos_encl2 _ (427/1024) (isub (227801417/250000000) (4586952291/5000000000) (imul_nn (914284851/1000000000) (571444547/625000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-3079183/1000000000) (3079183/1000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (796098561/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119634391/10000000000) := sin_encl2 _ (427/1024) (iadd (796098561/2000000000) (4119634391/10000000000) (imul_nn (253125317/625000000) (1012530531/2500000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-69512267/10000000000) (69512267/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (78814141/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (648693167/1000000000) := imul_nn (78814141/125000000) (648693167/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (2754321069/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2913022101/10000000000) := imul_nn (2754321069/10000000000) (2913022101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (203814141/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1648693167/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2754321069/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2913022101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (679885/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705587/1048576) := imul_nn (679885/1048576) (705587/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1353/2048) (12851/1048576) (by norm_num) hx3
  have hc3 : (3910085997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3985586451/5000000000) := cos_encl2 _ (1353/2048) (isub (3910085997/5000000000) (3985586451/5000000000) (imul_nn (7895375951/10000000000) (1579193789/2000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-75203957/10000000000) (75203957/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (241561111/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1558257343/2500000000) := sin_encl2 _ (1353/2048) (iadd (241561111/400000000) (1558257343/2500000000) (imul_nn (3067899077/5000000000) (6136258993/10000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-96770379/10000000000) (96770379/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2181300683/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1150540041/2500000000) := imul_nn (2181300683/5000000000) (1150540041/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (842240773/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (899660559/2500000000) := imul_nn (842240773/2500000000) (899660559/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (10333866323/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10544545917/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6123284161/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6511664337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10544545917/10000000000) (-9687999677/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3616564707/10000000000) (3988394407/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6543902049/5000000000) (3451620123/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (769977861/1250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4053437611/5000000000) := iadd (769977861/1250000000) (4053437611/5000000000) (iadd (-692798121/1000000000) (-569960527/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6103439797/5000000000) (12917068749/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3255832169/10000000000) (-57405789/200000000) hM hI3 (by norm_num)
  have f3 := icmul (2526722319/2500000000) (2698981677/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (133788823/312500000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3033005821/5000000000) := isub (133788823/312500000) (3033005821/5000000000) (isub (3769292261/2500000000) (8086450459/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (769977861/1250000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (133788823/312500000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (49/80) (9686333/16777216) (769977861/1250000000) (133788823/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (91/160) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp9 rp10 h1 h2
  have hx2 : (51617/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (51617/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (419/1024) (2015/131072) (by norm_num) hx2
  have hc2 : (9112227401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9235638437/10000000000) := cos_encl2 _ (419/1024) (isub (9112227401/10000000000) (9235638437/10000000000) (imul_nn (9173390853/10000000000) (1834894997/2000000000) pt17.1 hd2.1 (by norm_num)) (imul_px (-15290863/2500000000) (15290863/2500000000) pt17.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (959264307/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119609997/10000000000) := sin_encl2 _ (419/1024) (iadd (959264307/2500000000) (4119609997/10000000000) (imul_nn (1989049271/5000000000) (3978568683/10000000000) pt17.2 hd2.1 (by norm_num)) (imul_px (-70520657/5000000000) (70520657/5000000000) pt17.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1542535167/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3195323511/5000000000) := imul_nn (1542535167/2500000000) (3195323511/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (51963547/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (570117021/2000000000) := imul_nn (51963547/200000000) (570117021/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4042535167/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8195323511/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (51963547/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (570117021/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp11 rp12 h1 h2
  have hx3 : (655187/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705709/1048576) := imul_nn (655187/1048576) (705709/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1329/2048) (25261/1048576) (by norm_num) hx3
  have hc3 : (977429311/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112922363/10000000000) := cos_encl2 _ (1329/2048) (isub (977429311/1250000000) (8112922363/10000000000) (imul_nn (3982511217/5000000000) (7967334417/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-72793973/5000000000) (72793973/5000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (233984641/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6235248083/10000000000) := sin_encl2 _ (1329/2048) (iadd (233984641/400000000) (6235248083/10000000000) (imul_nn (3020777611/5000000000) (3021654443/5000000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-191939197/10000000000) (191939197/10000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2107485241/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4525919011/10000000000) := imul_nn (2107485241/5000000000) (4525919011/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1576581971/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3478429421/10000000000) := imul_nn (1576581971/5000000000) (3478429421/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (407702223/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20916566033/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1437835323/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3164507263/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1225580041/1250000000) (-557405383/625000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3271075359/10000000000) (1938260699/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (6322455723/5000000000) (13577757033/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6111346477/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8535792303/10000000000) := iadd (6111346477/10000000000) (8535792303/10000000000) (iadd (-6533564969/10000000000) (-504196473/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5797015983/5000000000) (1601424587/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-74168139/250000000) (-503242363/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (4729745913/5000000000) (10435288263/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1837477759/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (631863043/1000000000) := isub (1837477759/5000000000) (631863043/1000000000) (isub (14110243781/10000000000) (986132641/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6111346477/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1837477759/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (49/80) (9359429/16777216) (6111346477/10000000000) (1837477759/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp19 rp20 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1496703471/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3164683691/5000000000) := imul_nn (1496703471/2500000000) (3164683691/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2305949689/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (325139447/1250000000) := imul_nn (2305949689/10000000000) (325139447/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3996703471/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8164683691/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2305949689/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (325139447/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp21 rp22 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2040895809/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (565120059/1250000000) := imul_nn (2040895809/5000000000) (565120059/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1371287283/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (315408613/1000000000) := imul_nn (1371287283/5000000000) (315408613/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (10034302751/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10425163927/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1009704851/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2877600853/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9122018437/10000000000) (-7525727063/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2650475233/10000000000) (3273270971/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6122687427/5000000000) (1695360177/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (115476633/200000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2327606331/2500000000) := iadd (115476633/200000000) (2327606331/2500000000) (iadd (-1617885801/2500000000) (-1063114023/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (329250559/312500000) (11858623967/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2517900747/10000000000) (-378639319/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (4113861849/5000000000) (946225839/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2966956093/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (768600127/1250000000) := isub (2966956093/10000000000) (768600127/1250000000) (isub (12429214483/10000000000) (7188262357/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (115476633/200000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2966956093/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (91/160) (4521779/8388608) (115476633/200000000) (2966956093/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (91/160) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp19 rp20 h1 h2
  have hx2 : (51617/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (51617/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (419/1024) (2015/131072) (by norm_num) hx2
  have hc2 : (9112227401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9235638437/10000000000) := cos_encl2 _ (419/1024) (isub (9112227401/10000000000) (9235638437/10000000000) (imul_nn (9173390853/10000000000) (1834894997/2000000000) pt17.1 hd2.1 (by norm_num)) (imul_px (-15290863/2500000000) (15290863/2500000000) pt17.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (959264307/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119609997/10000000000) := sin_encl2 _ (419/1024) (iadd (959264307/2500000000) (4119609997/10000000000) (imul_nn (1989049271/5000000000) (3978568683/10000000000) pt17.2 hd2.1 (by norm_num)) (imul_px (-70520657/5000000000) (70520657/5000000000) pt17.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (738568377/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (156342711/250000000) := imul_nn (738568377/1250000000) (156342711/250000000) hp2 hc2 (by norm_num)
  have hi2 : (155501449/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2789502857/10000000000) := imul_nn (155501449/625000000) (2789502857/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1988568377/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (406342711/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (155501449/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2789502857/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp21 rp22 h1 h2
  have hx3 : (655187/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705709/1048576) := imul_nn (655187/1048576) (705709/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1329/2048) (25261/1048576) (by norm_num) hx3
  have hc3 : (977429311/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112922363/10000000000) := cos_encl2 _ (1329/2048) (isub (977429311/1250000000) (8112922363/10000000000) (imul_nn (3982511217/5000000000) (7967334417/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-72793973/5000000000) (72793973/5000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (233984641/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6235248083/10000000000) := sin_encl2 _ (1329/2048) (iadd (233984641/400000000) (6235248083/10000000000) (imul_nn (3020777611/5000000000) (3021654443/5000000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-191939197/10000000000) (191939197/10000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (983817213/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4373173949/10000000000) := imul_nn (983817213/2500000000) (4373173949/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1471961417/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (840259011/2500000000) := imul_nn (1471961417/5000000000) (840259011/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4960953967/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20626882389/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2715973009/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6150538901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4512130523/5000000000) (-148828619/200000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3089419297/10000000000) (3767205077/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (2951451639/2500000000) (13119521847/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5870964807/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4722647987/5000000000) := iadd (5870964807/10000000000) (4722647987/5000000000) (iadd (-5934841749/10000000000) (-3674225873/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5643085137/5000000000) (1579245683/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-269086077/1000000000) (-509244939/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (4415884251/5000000000) (2520777033/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1620020949/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1623264433/2500000000) := isub (1620020949/5000000000) (1623264433/2500000000) (isub (1332315003/1000000000) (7662413117/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5870964807/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1620020949/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (49/80) (4521779/8388608) (5870964807/10000000000) (1620020949/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/40) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (91/160) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g4 | g4
      · 
        rcases le_total t (189/320) with g5 | g5
        · 
          exact bx2 σ t h1 g4 g2 g5
        · 
          exact bx3 σ t h1 g4 g5 h4
      · 
        exact bx4 σ t g4 g1 g2 h4
  · 
    rcases le_total t (91/160) with g6 | g6
    · 
      exact bx5 σ t g1 h2 h3 g6
    · 
      exact bx6 σ t g1 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (21/40) ≤ |s.im| → |s.im| ≤ (49/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T070_c5
end EM

#print axioms EM.RB_T070_c5.zeta_ne_zero_rect
