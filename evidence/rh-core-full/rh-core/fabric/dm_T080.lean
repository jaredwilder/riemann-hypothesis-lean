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


namespace RB_T080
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

theorem logb5 : (1609437912433167/1000000000000000) ≤ Real.log (((5:ℕ)):ℝ) ∧ Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/100000000000000) :=
  log_next 4 (by norm_num) 40 (693147180559479/500000000000000) (69314718056039/50000000000000) (1609437912433167/1000000000000000) (160943791243499/100000000000000) logb4.1 logb4.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb6 : (1791759469227121/1000000000000000) ≤ Real.log (((6:ℕ)):ℝ) ∧ Real.log (((6:ℕ)):ℝ) ≤ (358351893845789/200000000000000) :=
  log_next 5 (by norm_num) 40 (1609437912433167/1000000000000000) (160943791243499/100000000000000) (1791759469227121/1000000000000000) (358351893845789/200000000000000) logb5.1 logb5.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb7 : (1945910149054379/1000000000000000) ≤ Real.log (((7:ℕ)):ℝ) ∧ Real.log (((7:ℕ)):ℝ) ≤ (486477537264051/250000000000000) :=
  log_next 6 (by norm_num) 40 (1791759469227121/1000000000000000) (358351893845789/200000000000000) (1945910149054379/1000000000000000) (486477537264051/250000000000000) logb6.1 logb6.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((9993991261/10000000000) ≤ Real.cos (71/2048) ∧ Real.cos (71/2048) ≤ (4996995631/5000000000)) ∧ ((346610247/10000000000) ≤ Real.sin (71/2048) ∧ Real.sin (71/2048) ≤ (43326281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp3 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp4 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt5 : ((9945964671/10000000000) ≤ Real.cos (213/2048) ∧ Real.cos (213/2048) ≤ (77702849/78125000)) ∧ ((1038165091/10000000000) ≤ Real.sin (213/2048) ∧ Real.sin (213/2048) ≤ (259541273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt6 : ((9975972267/10000000000) ≤ Real.cos (71/1024) ∧ Real.cos (71/1024) ≤ (2493993067/2500000000)) ∧ ((692803957/10000000000) ≤ Real.sin (71/1024) ∧ Real.sin (71/1024) ≤ (346401979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((9625841419/10000000000) ≤ Real.cos (281/1024) ∧ Real.cos (281/1024) ≤ (481292071/500000000)) ∧ ((2709829693/10000000000) ≤ Real.sin (281/1024) ∧ Real.sin (281/1024) ≤ (1354914847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp11 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp12 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt13 : ((4873861573/5000000000) ≤ Real.cos (461/2048) ∧ Real.cos (461/2048) ≤ (9747723147/10000000000)) ∧ ((1116007779/5000000000) ≤ Real.sin (461/2048) ∧ Real.sin (461/2048) ≤ (2232015559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((4684863189/5000000000) ≤ Real.cos (731/2048) ∧ Real.cos (731/2048) ≤ (9369726379/10000000000)) ∧ ((3494027417/10000000000) ≤ Real.sin (731/2048) ∧ Real.sin (731/2048) ≤ (1747013709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((302015689/312500000) ≤ Real.cos (133/512) ∧ Real.cos (133/512) ≤ (9664502049/10000000000)) ∧ ((2568540471/10000000000) ≤ Real.sin (133/512) ∧ Real.sin (133/512) ≤ (321067559/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt20 : ((485349229/500000000) ≤ Real.cos (497/2048) ∧ Real.cos (497/2048) ≤ (9706984581/10000000000)) ∧ ((2403008603/10000000000) ≤ Real.sin (497/2048) ∧ Real.sin (497/2048) ≤ (600752151/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((1223055331/1250000000) ≤ Real.cos (213/1024) ∧ Real.cos (213/1024) ≤ (9784442649/10000000000)) ∧ ((413022133/2000000000) ≤ Real.sin (213/1024) ∧ Real.sin (213/1024) ≤ (1032555333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((1980800907/2000000000) ≤ Real.cos (71/512) ∧ Real.cos (71/512) ≤ (1238000567/1250000000)) ∧ ((1382278613/10000000000) ≤ Real.sin (71/512) ∧ Real.sin (71/512) ≤ (691139307/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((9569666657/10000000000) ≤ Real.cos (603/2048) ∧ Real.cos (603/2048) ≤ (4784833329/5000000000)) ∧ ((362747331/1250000000) ≤ Real.sin (603/2048) ∧ Real.sin (603/2048) ≤ (2901978649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((8930143633/10000000000) ≤ Real.cos (239/512) ∧ Real.cos (239/512) ≤ (4465071817/5000000000)) ∧ ((2250140811/5000000000) ≤ Real.sin (239/512) ∧ Real.sin (239/512) ≤ (4500281623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((473166547/500000000) ≤ Real.cos (337/1024) ∧ Real.cos (337/1024) ≤ (9463330941/10000000000)) ∧ ((1615964689/5000000000) ≤ Real.sin (337/1024) ∧ Real.sin (337/1024) ≤ (3231929379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((8668373181/10000000000) ≤ Real.cos (1069/2048) ∧ Real.cos (1069/2048) ≤ (4334186591/5000000000)) ∧ ((1246477697/2500000000) ≤ Real.sin (1069/2048) ∧ Real.sin (1069/2048) ≤ (4985910789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((8803766151/10000000000) ≤ Real.cos (253/512) ∧ Real.cos (253/512) ≤ (1100470769/1250000000)) ∧ ((296422033/625000000) ≤ Real.sin (253/512) ∧ Real.sin (253/512) ≤ (4742752529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((292050709/312500000) ≤ Real.cos (745/2048) ∧ Real.cos (745/2048) ≤ (9345622689/10000000000)) ∧ ((222374759/625000000) ≤ Real.sin (745/2048) ∧ Real.sin (745/2048) ≤ (711599229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((2095720739/2500000000) ≤ Real.cos (1181/2048) ∧ Real.cos (1181/2048) ≤ (8382882957/10000000000)) ∧ ((5452272309/10000000000) ≤ Real.sin (1181/2048) ∧ Real.sin (1181/2048) ≤ (545227231/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((7464884561/10000000000) ≤ Real.cos (1491/2048) ∧ Real.cos (1491/2048) ≤ (3732442281/5000000000)) ∧ ((3326991827/5000000000) ≤ Real.sin (1491/2048) ∧ Real.sin (1491/2048) ≤ (1330796731/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((4074719143/5000000000) ≤ Real.cos (633/1024) ∧ Real.cos (633/1024) ≤ (8149438287/10000000000)) ∧ ((5795399521/10000000000) ≤ Real.sin (633/1024) ∧ Real.sin (633/1024) ≤ (2897699761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((4591114061/5000000000) ≤ Real.cos (417/1024) ∧ Real.cos (417/1024) ≤ (9182228123/10000000000)) ∧ ((3960642209/10000000000) ≤ Real.sin (417/1024) ∧ Real.sin (417/1024) ≤ (396064221/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((8069445141/10000000000) ≤ Real.cos (647/1024) ∧ Real.cos (647/1024) ≤ (4034722571/5000000000)) ∧ ((2953136261/5000000000) ≤ Real.sin (647/1024) ∧ Real.sin (647/1024) ≤ (5906272523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((9281639191/10000000000) ≤ Real.cos (781/2048) ∧ Real.cos (781/2048) ≤ (1160204899/1250000000)) ∧ ((3721716529/10000000000) ≤ Real.sin (781/2048) ∧ Real.sin (781/2048) ≤ (372171653/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((9113203799/10000000000) ≤ Real.cos (869/2048) ∧ Real.cos (869/2048) ≤ (45566019/50000000)) ∧ ((82339581/200000000) ≤ Real.sin (869/2048) ∧ Real.sin (869/2048) ≤ (4116979051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((7820477011/10000000000) ≤ Real.cos (689/1024) ∧ Real.cos (689/1024) ≤ (1955119253/2500000000)) ∧ ((6232185757/10000000000) ≤ Real.sin (689/1024) ∧ Real.sin (689/1024) ≤ (3116092879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((6606431959/10000000000) ≤ Real.cos (1739/2048) ∧ Real.cos (1739/2048) ≤ (165160799/250000000)) ∧ ((7507000517/10000000000) ≤ Real.sin (1739/2048) ∧ Real.sin (1739/2048) ≤ (3753500259/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((9039430843/10000000000) ≤ Real.cos (905/2048) ∧ Real.cos (905/2048) ≤ (2259857711/2500000000)) ∧ ((4276527799/10000000000) ≤ Real.sin (905/2048) ∧ Real.sin (905/2048) ≤ (21382639/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((7647163489/10000000000) ≤ Real.cos (717/1024) ∧ Real.cos (717/1024) ≤ (764716349/1000000000)) ∧ ((6443670581/10000000000) ≤ Real.sin (717/1024) ∧ Real.sin (717/1024) ≤ (3221835291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((1585565499/2500000000) ≤ Real.cos (905/1024) ∧ Real.cos (905/1024) ≤ (6342261997/10000000000)) ∧ ((3865737729/5000000000) ≤ Real.sin (905/1024) ∧ Real.sin (905/1024) ≤ (7731475459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((1815333579/2000000000) ≤ Real.cos (887/2048) ∧ Real.cos (887/2048) ≤ (1134583487/1250000000)) ∧ ((1049228881/2500000000) ≤ Real.sin (887/2048) ∧ Real.sin (887/2048) ≤ (167876621/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((773454311/1000000000) ≤ Real.cos (703/1024) ∧ Real.cos (703/1024) ≤ (7734543111/10000000000)) ∧ ((6338520559/10000000000) ≤ Real.sin (703/1024) ∧ Real.sin (703/1024) ≤ (79231507/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((1295436003/2000000000) ≤ Real.cos (887/1024) ∧ Real.cos (887/1024) ≤ (404823751/625000000)) ∧ ((95235021/125000000) ≤ Real.sin (887/1024) ∧ Real.sin (887/1024) ≤ (7618801681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((8965029201/10000000000) ≤ Real.cos (235/512) ∧ Real.cos (235/512) ≤ (4482514601/5000000000)) ∧ ((553797281/1250000000) ≤ Real.sin (235/512) ∧ Real.sin (235/512) ≤ (4430378249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((3035235117/5000000000) ≤ Real.cos (1881/2048) ∧ Real.cos (1881/2048) ≤ (1214094047/2000000000)) ∧ ((7946659117/10000000000) ≤ Real.sin (1881/2048) ∧ Real.sin (1881/2048) ≤ (3973329559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((177715409/200000000) ≤ Real.cos (61/128) ∧ Real.cos (61/128) ≤ (8885770451/10000000000)) ∧ ((2293637041/5000000000) ≤ Real.sin (61/128) ∧ Real.sin (61/128) ≤ (4587274083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((7280171867/10000000000) ≤ Real.cos (1547/2048) ∧ Real.cos (1547/2048) ≤ (1820042967/2500000000)) ∧ ((428474299/625000000) ≤ Real.sin (1547/2048) ∧ Real.sin (1547/2048) ≤ (1371117757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((5791383299/10000000000) ≤ Real.cos (61/64) ∧ Real.cos (61/64) ≤ (57913833/100000000)) ∧ ((8152292897/10000000000) ≤ Real.sin (61/64) ∧ Real.sin (61/64) ≤ (4076146449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((559803287/1250000000) ≤ Real.cos (1133/1024) ∧ Real.cos (1133/1024) ≤ (4478426297/10000000000)) ∧ ((8941123973/10000000000) ≤ Real.sin (1133/1024) ∧ Real.sin (1133/1024) ≤ (4470561987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((8925744569/10000000000) ≤ Real.cos (479/1024) ∧ Real.cos (479/1024) ≤ (892574457/1000000000)) ∧ ((2254500159/5000000000) ≤ Real.sin (479/1024) ∧ Real.sin (479/1024) ≤ (4509000319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((1474643461/2000000000) ≤ Real.cos (1519/2048) ∧ Real.cos (1519/2048) ≤ (3686608653/5000000000)) ∧ ((6755417571/10000000000) ≤ Real.sin (1519/2048) ∧ Real.sin (1519/2048) ≤ (1688854393/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((8806080899/10000000000) ≤ Real.cos (1011/2048) ∧ Real.cos (1011/2048) ≤ (88060809/100000000)) ∧ ((4738453249/10000000000) ≤ Real.sin (1011/2048) ∧ Real.sin (1011/2048) ≤ (18953813/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((7090016267/10000000000) ≤ Real.cos (1603/2048) ∧ Real.cos (1603/2048) ≤ (1772504067/2500000000)) ∧ ((3526034221/5000000000) ≤ Real.sin (1603/2048) ∧ Real.sin (1603/2048) ≤ (7052068443/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((2752668291/5000000000) ≤ Real.cos (2023/2048) ∧ Real.cos (2023/2048) ≤ (5505336583/10000000000)) ∧ ((8348129677/10000000000) ≤ Real.sin (2023/2048) ∧ Real.sin (2023/2048) ≤ (4174064839/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((514617307/1250000000) ≤ Real.cos (587/512) ∧ Real.cos (587/512) ≤ (4116938457/10000000000)) ∧ ((4556611069/5000000000) ≤ Real.sin (587/512) ∧ Real.sin (587/512) ≤ (9113222139/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((2897262979/10000000000) ≤ Real.cos (2615/2048) ∧ Real.cos (2615/2048) ≤ (144863149/500000000)) ∧ ((9571095403/10000000000) ≤ Real.sin (2615/2048) ∧ Real.sin (2615/2048) ≤ (2392773851/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((4360715801/5000000000) ≤ Real.cos (1047/2048) ∧ Real.cos (1047/2048) ≤ (8721431603/10000000000)) ∧ ((2446253809/5000000000) ≤ Real.sin (1047/2048) ∧ Real.sin (1047/2048) ≤ (4892507619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((689455993/1000000000) ≤ Real.cos (1659/2048) ∧ Real.cos (1659/2048) ≤ (6894559931/10000000000)) ∧ ((3621637867/5000000000) ≤ Real.sin (1659/2048) ∧ Real.sin (1659/2048) ≤ (1448655147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((5212673839/10000000000) ≤ Real.cos (1047/1024) ∧ Real.cos (1047/1024) ≤ (65158423/125000000)) ∧ ((266685441/312500000) ≤ Real.sin (1047/1024) ∧ Real.sin (1047/1024) ≤ (8533934113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((1234632557/5000000000) ≤ Real.cos (1353/1024) ∧ Real.cos (1353/1024) ≤ (493853023/2000000000)) ∧ ((1211292761/1250000000) ≤ Real.sin (1353/1024) ∧ Real.sin (1353/1024) ≤ (9690342089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((1353212949/10000000000) ≤ Real.cos (2939/2048) ∧ Real.cos (2939/2048) ≤ (27064259/200000000)) ∧ ((4954008849/5000000000) ≤ Real.sin (2939/2048) ∧ Real.sin (2939/2048) ≤ (9908017699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((863654991/1000000000) ≤ Real.cos (541/1024) ∧ Real.cos (541/1024) ≤ (8636549911/10000000000)) ∧ ((157526057/312500000) ≤ Real.sin (541/1024) ∧ Real.sin (541/1024) ≤ (201633353/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((6690320713/10000000000) ≤ Real.cos (429/512) ∧ Real.cos (429/512) ≤ (3345160357/5000000000)) ∧ ((7432335349/10000000000) ≤ Real.sin (429/512) ∧ Real.sin (429/512) ≤ (148646707/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((2456873389/5000000000) ≤ Real.cos (2165/2048) ∧ Real.cos (2165/2048) ≤ (4913746779/10000000000)) ∧ ((272171341/312500000) ≤ Real.sin (2165/2048) ∧ Real.sin (2165/2048) ≤ (8709482913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((3370158751/10000000000) ≤ Real.cos (2513/2048) ∧ Real.cos (2513/2048) ≤ (105317461/312500000)) ∧ ((9414989643/10000000000) ≤ Real.sin (2513/2048) ∧ Real.sin (2513/2048) ≤ (2353747411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((4273305897/5000000000) ≤ Real.cos (559/1024) ∧ Real.cos (559/1024) ≤ (1709322359/2000000000)) ∧ ((1038372319/2000000000) ≤ Real.sin (559/1024) ∧ Real.sin (559/1024) ≤ (1297965399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((6484617161/10000000000) ≤ Real.cos (443/512) ∧ Real.cos (443/512) ≤ (3242308581/5000000000)) ∧ ((7612472677/10000000000) ≤ Real.sin (443/512) ∧ Real.sin (443/512) ≤ (3806236339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((4608914633/10000000000) ≤ Real.cos (559/512) ∧ Real.cos (559/512) ≤ (2304457317/5000000000)) ∧ ((887456511/1000000000) ≤ Real.sin (559/512) ∧ Real.sin (559/512) ≤ (8874565111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((1492965683/5000000000) ≤ Real.cos (649/512) ∧ Real.cos (649/512) ≤ (2985931367/10000000000)) ∧ ((9543804999/10000000000) ≤ Real.sin (649/512) ∧ Real.sin (649/512) ≤ (1908761/2000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((8764094751/10000000000) ≤ Real.cos (1029/2048) ∧ Real.cos (1029/2048) ≤ (273877961/312500000)) ∧ ((18811197/39062500) ≤ Real.sin (1029/2048) ∧ Real.sin (1029/2048) ≤ (4815666433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((6992941649/10000000000) ≤ Real.cos (1631/2048) ∧ Real.cos (1631/2048) ≤ (139858833/200000000)) ∧ ((3574170081/5000000000) ≤ Real.sin (1631/2048) ∧ Real.sin (1631/2048) ≤ (7148340163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((2680935681/5000000000) ≤ Real.cos (1029/1024) ∧ Real.cos (1029/1024) ≤ (5361871363/10000000000)) ∧ ((422049569/500000000) ≤ Real.sin (1029/1024) ∧ Real.sin (1029/1024) ≤ (8440991381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((4295956351/5000000000) ≤ Real.cos (275/512) ∧ Real.cos (275/512) ≤ (8591912703/10000000000)) ∧ ((5116545329/10000000000) ≤ Real.sin (275/512) ∧ Real.sin (275/512) ≤ (511654533/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((131761693/200000000) ≤ Real.cos (109/128) ∧ Real.cos (109/128) ≤ (6588084651/10000000000)) ∧ ((940388389/1250000000) ≤ Real.sin (109/128) ∧ Real.sin (109/128) ≤ (7523107113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((4764192777/10000000000) ≤ Real.cos (275/256) ∧ Real.cos (275/256) ≤ (2382096389/5000000000)) ∧ ((4396091081/5000000000) ≤ Real.sin (275/256) ∧ Real.sin (275/256) ≤ (8792182163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((4500747761/5000000000) ≤ Real.cos (923/2048) ∧ Real.cos (923/2048) ≤ (9001495523/10000000000)) ∧ ((1088952431/2500000000) ≤ Real.sin (923/2048) ∧ Real.sin (923/2048) ≤ (174232389/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((7558354481/10000000000) ≤ Real.cos (731/1024) ∧ Real.cos (731/1024) ≤ (3779177241/5000000000)) ∧ ((6547616171/10000000000) ≤ Real.sin (731/1024) ∧ Real.sin (731/1024) ≤ (1636904043/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((2169523687/2500000000) ≤ Real.cos (1065/2048) ∧ Real.cos (1065/2048) ≤ (8678094749/10000000000)) ∧ ((4968970873/10000000000) ≤ Real.sin (1065/2048) ∧ Real.sin (1065/2048) ≤ (2484485437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((1881012121/2000000000) ≤ Real.cos (355/1024) ∧ Real.cos (355/1024) ≤ (4702530303/5000000000)) ∧ ((21236057/62500000) ≤ Real.sin (355/1024) ∧ Real.sin (355/1024) ≤ (3397769121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((884510993/1000000000) ≤ Real.cos (497/1024) ∧ Real.cos (497/1024) ≤ (8845109931/10000000000)) ∧ ((4665193491/10000000000) ≤ Real.sin (497/1024) ∧ Real.sin (497/1024) ≤ (1166298373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (0) ≤ t) (h4 : t ≤ (1/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (1/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (0) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71/1024) := imul_nn (0) (71/1024) hT hL2 (by norm_num)
  have hd2 := dtrig _ (71/2048) (71/2048) (by norm_num) hx2
  have hc2 : (9975969257/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (625375471/625000000) := cos_encl2 _ (71/2048) (isub (9975969257/10000000000) (625375471/625000000) (imul_nn (9987985531/10000000000) (4996995631/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6008137/5000000000) (6008137/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-3471/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5544653/80000000) := sin_encl2 _ (71/2048) (iadd (-3471/500000000) (5544653/80000000) (imul_nn (346401957/10000000000) (43326281/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-346471377/10000000000) (346471377/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6755004117/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (141506349/200000000) := imul_nn (6755004117/10000000000) (141506349/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-767/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (490082833/10000000000) := imul_px (-767/156250000) (490082833/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16755004117/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (341506349/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-767/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (490082833/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-341506349/400000000) (-7330314301/10000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-4909/10000000000) (12252071/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (6755004117/5000000000) (141506349/100000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (24861723/50000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6869328883/10000000000) := iadd (24861723/50000000) (6869328883/10000000000) (iadd (-4268831817/5000000000) (-7281306017/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (341506349/2000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-245041417/10000000000) (767/312500000) hM hI2 (by norm_num)
  have f3 := icmul (-767/78125000) (490082833/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-98019021/1000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (976335669/5000000000) := isub (-98019021/1000000000) (976335669/5000000000) (isub (-767/312500000) (976286581/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (24861723/50000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (1/10) (5931643/8388608) (24861723/50000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (0) ≤ t) (h4 : t ≤ (1/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (1/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (0) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71/1024) := imul_nn (0) (71/1024) hT hL2 (by norm_num)
  have hd2 := dtrig _ (71/2048) (71/2048) (by norm_num) hx2
  have hc2 : (9975969257/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (625375471/625000000) := cos_encl2 _ (71/2048) (isub (9975969257/10000000000) (625375471/625000000) (imul_nn (9987985531/10000000000) (4996995631/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6008137/5000000000) (6008137/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-3471/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5544653/80000000) := sin_encl2 _ (71/2048) (iadd (-3471/500000000) (5544653/80000000) (imul_nn (346401957/10000000000) (43326281/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-346471377/10000000000) (346471377/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (323430709/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (211729589/312500000) := imul_nn (323430709/500000000) (211729589/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-47007/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (58663113/1250000000) := imul_px (-47007/10000000000) (58663113/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (823430709/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (524229589/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-47007/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (58663113/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3669607123/5000000000) (-6175730317/10000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-4701/10000000000) (46930491/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (323430709/250000000) (211729589/156250000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5598009413/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (742189387/1000000000) := iadd (5598009413/10000000000) (742189387/1000000000) (iadd (-7339218947/10000000000) (-3064399913/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (335506937/2000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-3208139/156250000) (10283/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (-47007/5000000000) (58663113/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-469315187/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (376589919/2000000000) := isub (-469315187/5000000000) (376589919/2000000000) (isub (-10283/5000000000) (1882855581/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5598009413/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (1/10) (11360321/16777216) (5598009413/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1/10) ≤ t) (h4 : t ≤ (1/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/10) ≤ t ∧ t ≤ (1/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (72681/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145431/1048576) := imul_nn (72681/1048576) (145431/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (213/2048) (36375/1048576) (by norm_num) hx2
  have hc2 : (9903966389/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9981978519/10000000000) := cos_encl2 _ (213/2048) (isub (9903966389/10000000000) (9981978519/10000000000) (imul_nn (2484995059/2500000000) (77702849/78125000) pt5.1 hd2.1 (by norm_num)) (imul_px (-36013847/10000000000) (36013847/10000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (692515879/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (276637929/2000000000) := sin_encl2 _ (213/2048) (iadd (692515879/10000000000) (276637929/2000000000) (imul_nn (64846277/625000000) (259541273/2500000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-345024553/10000000000) (345024553/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1676562247/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1411665273/2000000000) := imul_nn (1676562247/2500000000) (1411665273/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (234460807/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (978063009/10000000000) := imul_nn (234460807/5000000000) (978063009/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4176562247/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3411665273/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (234460807/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (978063009/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-8529163183/10000000000) (-1827245983/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (46892161/10000000000) (97806301/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (1676562247/1250000000) (1411665273/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2465113477/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (35016407/50000000) := iadd (2465113477/5000000000) (35016407/50000000) (iadd (-4241135511/5000000000) (-711337133/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (835312449/5000000000) (3411665273/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-97806301/2000000000) (-102576603/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (234460807/2500000000) (978063009/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-40173957/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (59257071/200000000) := isub (-40173957/5000000000) (59257071/200000000) (isub (234472263/1250000000) (1950348389/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2465113477/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (1/5) (5931643/8388608) (2465113477/5000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1/10) ≤ t) (h4 : t ≤ (1/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/10) ≤ t ∧ t ≤ (1/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (72681/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145431/1048576) := imul_nn (72681/1048576) (145431/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (213/2048) (36375/1048576) (by norm_num) hx2
  have hc2 : (9903966389/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9981978519/10000000000) := cos_encl2 _ (213/2048) (isub (9903966389/10000000000) (9981978519/10000000000) (imul_nn (2484995059/2500000000) (77702849/78125000) pt5.1 hd2.1 (by norm_num)) (imul_px (-36013847/10000000000) (36013847/10000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (692515879/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (276637929/2000000000) := sin_encl2 _ (213/2048) (iadd (692515879/10000000000) (276637929/2000000000) (imul_nn (64846277/625000000) (259541273/2500000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-345024553/10000000000) (345024553/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1605481527/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (675907613/1000000000) := imul_nn (1605481527/2500000000) (675907613/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (224520441/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (936596297/10000000000) := imul_nn (224520441/5000000000) (936596297/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4105481527/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1675907613/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (224520441/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (936596297/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7332095807/10000000000) (-615822229/1000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (5613011/1250000000) (9365963/500000000) hT hI2 (by norm_num)
  have e3 := icmul (1605481527/1250000000) (675907613/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5556660497/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (754724923/1000000000) := iadd (5556660497/10000000000) (754724923/1000000000) (iadd (-7287191719/10000000000) (-597090303/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (164219261/1000000000) (1675907613/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-5122011/125000000) (-16839033/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (224520441/2500000000) (936596297/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-31304827/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1431747171/5000000000) := isub (-31304827/5000000000) (1431747171/5000000000) (isub (90529147/500000000) (1880788053/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5556660497/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (1/5) (11360321/16777216) (5556660497/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ t) (h4 : t ≤ (1/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (1/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (0) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71/512) := imul_nn (0) (71/512) hT hL2 (by norm_num)
  have hd2 := dtrig _ (71/1024) (71/1024) (by norm_num) hx2
  have hc2 : (198079129/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (62650053/62500000) := cos_encl2 _ (71/1024) (isub (198079129/200000000) (62650053/62500000) (imul_nn (4975996331/5000000000) (2493993067/2500000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-12009053/2500000000) (12009053/2500000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-554751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (346124337/2500000000) := sin_encl2 _ (71/1024) (iadd (-554751/10000000000) (346124337/2500000000) (imul_nn (691138639/10000000000) (346401979/5000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-69169339/1000000000) (69169339/1000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5888926369/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6499766743/10000000000) := imul_nn (5888926369/10000000000) (6499766743/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-11241/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (179547131/2000000000) := imul_px (-11241/312500000) (179547131/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15888926369/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16499766743/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-11241/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (179547131/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6187412529/10000000000) (-496528949/1250000000) hM hS2 (by norm_num)
  have e2 := imul_px (-71943/10000000000) (179547131/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (5888926369/5000000000) (6499766743/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2795184133/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (368273961/400000000) := iadd (2795184133/5000000000) (368273961/400000000) (iadd (-773435559/1250000000) (-3792684461/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (3299953349/10000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-336650871/10000000000) (33723/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (-11241/156250000) (179547131/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-897803101/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (909330911/2500000000) := isub (-897803101/5000000000) (909330911/2500000000) (isub (-33723/2500000000) (181830211/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2795184133/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (1/5) (10878681/16777216) (2795184133/5000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1/5) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/5) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (145363/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218157/1048576) := imul_nn (145363/1048576) (218157/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (355/2048) (36397/1048576) (by norm_num) hx2
  have hc2 : (2446085349/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9910009223/10000000000) := cos_encl2 _ (355/2048) (isub (2446085349/2500000000) (9910009223/10000000000) (imul_nn (4922104167/5000000000) (1970028457/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-29933469/5000000000) (29933469/5000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (690892409/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2066638133/10000000000) := sin_encl2 _ (355/2048) (iadd (690892409/5000000000) (2066638133/10000000000) (imul_nn (861845983/5000000000) (344946197/2000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-85476787/2500000000) (85476787/2500000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1656311901/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (875929547/1250000000) := imul_nn (1656311901/2500000000) (875929547/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (935644637/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1461334183/10000000000) := imul_nn (935644637/10000000000) (1461334183/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4156311901/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2125929547/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (935644637/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1461334183/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp11 rp12 h1 h2
  have hx3 : (114947/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (172797/524288) := imul_nn (114947/524288) (172797/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (281/1024) (28925/524288) (by norm_num) hx3
  have hc3 : (1182711337/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1955068577/2000000000) := cos_encl2 _ (281/1024) (isub (1182711337/1250000000) (1955068577/2000000000) (imul_nn (9611192161/10000000000) (481292071/500000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-29900293/2000000000) (29900293/2000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (271830931/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (25319437/78125000) := sin_encl2 _ (281/1024) (iadd (271830931/1250000000) (25319437/78125000) (imul_nn (270570569/1000000000) (1354914847/5000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-265529121/5000000000) (265529121/5000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (5100208597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5643798493/10000000000) := imul_nn (5100208597/10000000000) (5643798493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (586108549/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1871128069/10000000000) := imul_nn (586108549/5000000000) (1871128069/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (21725456201/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (22651234869/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (421572347/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (833115563/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2265123487/2000000000) (-9504887087/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (421572347/10000000000) (249934669/2500000000) hT hI3 (by norm_num)
  have e3 := icmul (15300625791/10000000000) (16931395479/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4396580703/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2106561767/2500000000) := iadd (4396580703/10000000000) (2106561767/2500000000) (iadd (-340751409/312500000) (-8505148411/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (108627281/250000000) (6795370461/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-833115563/5000000000) (-922189509/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1758325647/5000000000) (5613384207/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (-173051729/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (4944950293/10000000000) := isub (-173051729/5000000000) (4944950293/10000000000) (isub (5267280749/10000000000) (8461601587/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4396580703/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 3 σ t (1/2) (9/16) (3/10) (9686333/16777216) (4396580703/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1/5) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/5) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (145363/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218157/1048576) := imul_nn (145363/1048576) (218157/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (355/2048) (36397/1048576) (by norm_num) hx2
  have hc2 : (2446085349/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9910009223/10000000000) := cos_encl2 _ (355/2048) (isub (2446085349/2500000000) (9910009223/10000000000) (imul_nn (4922104167/5000000000) (1970028457/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-29933469/5000000000) (29933469/5000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (690892409/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2066638133/10000000000) := sin_encl2 _ (355/2048) (iadd (690892409/5000000000) (2066638133/10000000000) (imul_nn (861845983/5000000000) (344946197/2000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-85476787/2500000000) (85476787/2500000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1586089729/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (209698241/312500000) := imul_nn (1586089729/2500000000) (209698241/312500000) hp2 hc2 (by norm_num)
  have hi2 : (13999631/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (279875667/2000000000) := imul_nn (13999631/156250000) (279875667/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4086089729/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (522198241/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (13999631/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (279875667/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3655387687/5000000000) (-6129134593/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (44798819/2500000000) (419813501/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (1586089729/1250000000) (209698241/156250000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2778568867/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1927841583/2500000000) := iadd (2778568867/5000000000) (1927841583/2500000000) (iadd (-3565790049/5000000000) (-1427330273/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3268871783/10000000000) (2506551557/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-306114011/5000000000) (-41998893/1250000000) hM hI2 (by norm_num)
  have f3 := icmul (13999631/78125000) (279875667/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (806106257/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (59896537/156250000) := isub (806106257/10000000000) (59896537/156250000) (isub (3604862927/10000000000) (87895799/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2778568867/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (806106257/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (3/10) (11360321/16777216) (2778568867/5000000000) (806106257/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/10) ≤ t) (h4 : t ≤ (7/20)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (7/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (217677/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254387/1048576) := imul_nn (217677/1048576) (254387/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (461/2048) (18355/1048576) (by norm_num) hx2
  have hc2 : (9707158979/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9786793893/10000000000) := cos_encl2 _ (461/2048) (isub (9707158979/10000000000) (9786793893/10000000000) (imul_nn (389849189/400000000) (9747723147/10000000000) pt13.1 hd2.1 (by norm_num)) (imul_px (-19535373/5000000000) (19535373/5000000000) pt13.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (128815169/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (600661613/2500000000) := sin_encl2 _ (461/2048) (iadd (128815169/625000000) (600661613/2500000000) (imul_nn (2231673597/10000000000) (2232015559/10000000000) pt13.2 hd2.1 (by norm_num)) (imul_px (-170630893/10000000000) (170630893/10000000000) pt13.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6572985259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (173007749/250000000) := imul_nn (6572985259/10000000000) (173007749/250000000) hp2 hc2 (by norm_num)
  have hi2 : (1395588899/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (106183/625000) := imul_nn (1395588899/10000000000) (106183/625000) hp2 hs2 (by norm_num)
  have hS2 : (16572985259/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (423007749/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1395588899/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (106183/625000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp11 rp12 h1 h2
  have hx3 : (345351/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403193/1048576) := imul_nn (345351/1048576) (403193/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (731/2048) (28921/1048576) (by norm_num) hx3
  have hc3 : (926979297/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9466095901/10000000000) := cos_encl2 _ (731/2048) (isub (926979297/1000000000) (9466095901/10000000000) (imul_nn (2341540623/2500000000) (9369726379/10000000000) pt14.1 hd3.1 (by norm_num)) (imul_px (-48184761/5000000000) (48184761/5000000000) pt14.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (646853997/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (750491171/2000000000) := sin_encl2 _ (731/2048) (iadd (646853997/2000000000) (750491171/2000000000) (imul_nn (1746349211/5000000000) (1747013709/5000000000) pt14.2 hd3.1 (by norm_num)) (imul_px (-258428437/10000000000) (258428437/10000000000) pt14.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (199870739/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1366313653/2500000000) := imul_nn (199870739/400000000) (1366313653/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1743393661/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2166482031/10000000000) := imul_nn (1743393661/10000000000) (2166482031/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (10784876867/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5596391143/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (19618641/62500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3865410031/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-5596391143/5000000000) (-4718383629/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (58855923/625000000) (1352893511/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (599612217/400000000) (4098940959/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4739217907/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8311890089/10000000000) := iadd (4739217907/10000000000) (8311890089/10000000000) (iadd (-5125543759/5000000000) (-8083873747/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (161773153/250000000) (7834947601/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-241588127/1250000000) (-137330487/1000000000) hM hI3 (by norm_num)
  have f3 := icmul (5230180983/10000000000) (6499446093/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1344784897/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2268735817/5000000000) := isub (1344784897/10000000000) (2268735817/5000000000) (isub (784423099/1000000000) (9767652617/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4739217907/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1344784897/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (7/20) (9686333/16777216) (4739217907/10000000000) (1344784897/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/20) ≤ t) (h4 : t ≤ (2/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (2/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (254041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290727/1048576) := imul_nn (254041/1048576) (290727/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/512) (18343/1048576) (by norm_num) hx2
  have hc2 : (2404522799/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1941886833/2000000000) := cos_encl2 _ (133/512) (isub (2404522799/2500000000) (1941886833/2000000000) (imul_nn (603938957/625000000) (9664502049/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-11233029/2500000000) (11233029/2500000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1199541967/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (684401001/2500000000) := sin_encl2 _ (133/512) (iadd (1199541967/5000000000) (684401001/2500000000) (imul_nn (1284073733/5000000000) (321067559/1250000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-42265883/2500000000) (42265883/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (103988817/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6865608359/10000000000) := imul_nn (103988817/156250000) (6865608359/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1660057623/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (483944703/2500000000) := imul_nn (1660057623/10000000000) (483944703/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (260238817/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16865608359/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1660057623/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (483944703/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-421640209/500000000) (-780716451/1000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (72627521/1250000000) (30972461/400000000) hT hI2 (by norm_num)
  have e3 := icmul (103988817/78125000) (6865608359/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1364696141/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6698363733/10000000000) := iadd (1364696141/2500000000) (6698363733/10000000000) (iadd (-1962946003/2500000000) (-1406570597/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11658699/20000000) (421640209/625000000) hT hS2 (by norm_num)
  have f2 := imul_py (-483944703/5000000000) (-77815201/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (1660057623/5000000000) (483944703/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1367971943/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (137313047/312500000) := isub (1367971943/5000000000) (137313047/312500000) (isub (660750151/1000000000) (30856531/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1364696141/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1367971943/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (1/2) (17/32) (2/5) (5931643/8388608) (1364696141/2500000000) (1367971943/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/20) ≤ t) (h4 : t ≤ (2/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (2/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (254041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290727/1048576) := imul_nn (254041/1048576) (290727/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/512) (18343/1048576) (by norm_num) hx2
  have hc2 : (2404522799/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1941886833/2000000000) := cos_encl2 _ (133/512) (isub (2404522799/2500000000) (1941886833/2000000000) (imul_nn (603938957/625000000) (9664502049/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-11233029/2500000000) (11233029/2500000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1199541967/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (684401001/2500000000) := sin_encl2 _ (133/512) (iadd (1199541967/5000000000) (684401001/2500000000) (imul_nn (1284073733/5000000000) (321067559/1250000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-42265883/2500000000) (42265883/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1302535001/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1679623097/2500000000) := imul_nn (1302535001/2000000000) (1679623097/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (324897189/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (118393689/625000000) := imul_nn (324897189/2000000000) (118393689/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3302535001/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4179623097/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (324897189/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (118393689/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7836793307/10000000000) (-3612147657/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (3553563/62500000) (75771961/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (1302535001/1000000000) (1679623097/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5757126783/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (435650567/625000000) := iadd (5757126783/10000000000) (435650567/625000000) (iadd (-7268223227/10000000000) (-808321963/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5779436251/10000000000) (1671849239/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-221988167/2500000000) (-3553563/50000000) hM hI2 (by norm_num)
  have f3 := icmul (324897189/1000000000) (118393689/312500000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2701550803/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2163188867/5000000000) := isub (2701550803/10000000000) (2163188867/5000000000) (isub (6490148851/10000000000) (946918703/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5757126783/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2701550803/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (2/5) (1451135/2097152) (5757126783/10000000000) (2701550803/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx10 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/10) ≤ t) (h4 : t ≤ (2/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (2/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (218045/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290883/1048576) := imul_nn (218045/1048576) (290883/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (497/2048) (36419/1048576) (by norm_num) hx2
  have hc2 : (9617668829/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (611902847/625000000) := cos_encl2 _ (497/2048) (isub (9617668829/10000000000) (611902847/625000000) (imul_nn (48505649/50000000) (9706984581/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-83460971/10000000000) (83460971/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2064417547/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1370075141/5000000000) := sin_encl2 _ (497/2048) (iadd (2064417547/10000000000) (1370075141/5000000000) (imul_nn (96062369/400000000) (600752151/2500000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-168570839/5000000000) (168570839/5000000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6236285153/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1325876763/2000000000) := imul_nn (6236285153/10000000000) (1325876763/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (669304419/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (9277161/50000000) := imul_nn (669304419/5000000000) (9277161/50000000) hp2 hs2 (by norm_num)
  have hS2 : (16236285153/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3325876763/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (669304419/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (9277161/50000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-363767771/500000000) (-1522151733/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (401582651/10000000000) (9277161/125000000) hT hI2 (by norm_num)
  have e3 := icmul (6236285153/5000000000) (1325876763/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5598797537/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3956166789/5000000000) := iadd (5598797537/10000000000) (3956166789/5000000000) (iadd (-6873772769/10000000000) (-1336608513/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (974177109/2000000000) (3325876763/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-202937897/2500000000) (-250989157/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (669304419/2500000000) (9277161/25000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1661999459/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2393143719/5000000000) := isub (1661999459/10000000000) (2393143719/5000000000) (isub (5372863859/10000000000) (3731752557/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5598797537/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1661999459/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (2/5) (11360321/16777216) (5598797537/10000000000) (1661999459/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx11 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1/5) ≤ t) (h4 : t ≤ (2/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/5) ≤ t ∧ t ≤ (2/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (145363/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290861/1048576) := imul_nn (145363/1048576) (290861/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (213/1024) (72749/1048576) (by norm_num) hx2
  have hc2 : (300550603/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9927717659/10000000000) := cos_encl2 _ (213/1024) (isub (300550603/312500000) (9927717659/10000000000) (imul_nn (4880447153/5000000000) (9784442649/10000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-14327501/1000000000) (14327501/1000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (138130713/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2743944073/10000000000) := sin_encl2 _ (213/1024) (iadd (138130713/1000000000) (2743944073/10000000000) (imul_nn (2060140537/10000000000) (1032555333/5000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-678833407/10000000000) (678833407/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2859334659/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6437329857/10000000000) := imul_nn (2859334659/5000000000) (6437329857/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (410664971/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (444806997/2500000000) := imul_nn (410664971/5000000000) (444806997/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7859334659/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16437329857/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (410664971/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (444806997/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6163998697/10000000000) (-3929667329/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (41066497/2500000000) (177922799/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (2859334659/2500000000) (6437329857/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5437605927/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9656683581/10000000000) := iadd (5437605927/10000000000) (9656683581/10000000000) (iadd (-5999732709/10000000000) (-3217976133/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3143733863/10000000000) (6574931943/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-2606291/39062500) (-41066497/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (410664971/2500000000) (444806997/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-52347407/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1119896511/2000000000) := isub (-52347407/2500000000) (1119896511/2000000000) (isub (837266587/2500000000) (7242142439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5437605927/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (2/5) (10878681/16777216) (5437605927/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx12 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (2/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (2/5) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (0) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (71/256) := imul_nn (0) (71/256) hT hL2 (by norm_num)
  have hd2 := dtrig _ (71/512) (71/512) (by norm_num) hx2
  have hc2 : (9617094913/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1261960963/1250000000) := cos_encl2 _ (71/512) (isub (9617094913/10000000000) (1261960963/1250000000) (imul_nn (9808778081/10000000000) (1238000567/1250000000) pt22.1 hd2.1 (by norm_num)) (imul_px (-5990099/312500000) (5990099/312500000) pt22.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-11047/25000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1377842747/5000000000) := sin_encl2 _ (71/512) (iadd (-11047/25000000) (1377842747/5000000000) (imul_nn (17112351/125000000) (691139307/5000000000) pt22.2 hd2.1 (by norm_num)) (imul_px (-8583793/62500000) (8583793/62500000) pt22.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (480854631/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3001466719/5000000000) := imul_nn (480854631/1000000000) (3001466719/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-525487/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1638540839/10000000000) := imul_px (-525487/2000000000) (1638540839/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1480854631/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8001466719/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-525487/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1638540839/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-50009167/125000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-525487/5000000000) (40963521/625000000) hT hI2 (by norm_num)
  have e3 := icmul (480854631/500000000) (3001466719/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2807654143/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3165320803/2500000000) := iadd (2807654143/5000000000) (3165320803/2500000000) (iadd (-2000892167/5000000000) (40963521/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (50009167/78125000) hT hS2 (by norm_num)
  have f2 := imul_nx (-40963521/1000000000) (656859/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-525487/1000000000) (1638540839/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-3277738537/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (213001983/312500000) := isub (-3277738537/10000000000) (213001983/312500000) (isub (-656859/10000000000) (3405404293/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2807654143/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (3/4) (1) (2/5) (9975795/16777216) (2807654143/5000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx13 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2/5) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (72601/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (72601/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (603/2048) (4583/262144) (by norm_num) hx2
  have hc2 : (9517469597/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (300637539/312500000) := cos_encl2 _ (603/2048) (isub (9517469597/10000000000) (300637539/312500000) (imul_nn (9568204187/10000000000) (4784833329/5000000000) pt25.1 hd2.1 (by norm_num)) (imul_px (-5073459/1000000000) (5073459/1000000000) pt25.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1367115497/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (767320703/2500000000) := sin_encl2 _ (603/2048) (iadd (1367115497/5000000000) (767320703/2500000000) (imul_nn (2901535157/10000000000) (2901978649/10000000000) pt25.2 hd2.1 (by norm_num)) (imul_px (-167304163/10000000000) (167304163/10000000000) pt25.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6585658691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1360530513/2000000000) := imul_nn (6585658691/10000000000) (1360530513/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1891964237/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1085155601/5000000000) := imul_nn (1891964237/10000000000) (1085155601/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (16585658691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3360530513/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1891964237/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1085155601/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (460553/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (518391/1048576) := imul_nn (460553/1048576) (518391/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (239/512) (28919/1048576) (by norm_num) hx3
  have hc3 : (8802632767/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1810851657/2000000000) := cos_encl2 _ (239/512) (isub (8802632767/10000000000) (1810851657/2000000000) (imul_nn (4463373709/5000000000) (4465071817/5000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-124114651/10000000000) (124114651/10000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (850456589/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4746568801/10000000000) := sin_encl2 _ (239/512) (iadd (850456589/2000000000) (4746568801/10000000000) (imul_nn (4498570123/10000000000) (4500281623/10000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-123143589/5000000000) (123143589/5000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (982136397/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (326717499/625000000) := imul_nn (982136397/2000000000) (326717499/625000000) hp3 hc3 (by norm_num)
  have hi3 : (148262527/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (109617343/400000000) := imul_nn (148262527/625000000) (109617343/400000000) hp3 hs3 (by norm_num)
  have hS3 : (5374085169/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (22030132549/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4264164669/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4910744777/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-440602651/400000000) (-10076409691/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1705665867/10000000000) (44196703/200000000) hT hI3 (by norm_num)
  have e3 := icmul (2946409191/2000000000) (980152497/625000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5422645547/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (7815865411/10000000000) := iadd (5422645547/10000000000) (7815865411/10000000000) (iadd (-1163675051/1250000000) (-7866574541/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (859853627/1000000000) (309798739/312500000) hT hS3 (by norm_num)
  have f2 := imul_py (-2455372389/10000000000) (-499706797/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (444787581/625000000) (328852029/400000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2376062733/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5252330741/10000000000) := isub (2376062733/10000000000) (5252330741/10000000000) (isub (5298681729/5000000000) (12368932037/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5422645547/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2376062733/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (9/20) (9686333/16777216) (5422645547/10000000000) (2376062733/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx14 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2/5) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (72601/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (72601/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (603/2048) (4583/262144) (by norm_num) hx2
  have hc2 : (9517469597/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (300637539/312500000) := cos_encl2 _ (603/2048) (isub (9517469597/10000000000) (300637539/312500000) (imul_nn (9568204187/10000000000) (4784833329/5000000000) pt25.1 hd2.1 (by norm_num)) (imul_px (-5073459/1000000000) (5073459/1000000000) pt25.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1367115497/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (767320703/2500000000) := sin_encl2 _ (603/2048) (iadd (1367115497/5000000000) (767320703/2500000000) (imul_nn (2901535157/10000000000) (2901978649/10000000000) pt25.2 hd2.1 (by norm_num)) (imul_px (-167304163/10000000000) (167304163/10000000000) pt25.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6444541343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (832110701/1250000000) := imul_nn (6444541343/10000000000) (832110701/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (185142327/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (265475733/1250000000) := imul_nn (185142327/1000000000) (265475733/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (16444541343/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2082110701/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (185142327/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (265475733/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7807915129/10000000000) (-7194486837/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (185142327/2500000000) (955712639/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (6444541343/5000000000) (832110701/625000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1164347373/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3537498509/5000000000) := iadd (1164347373/2000000000) (3537498509/5000000000) (iadd (-7067345821/10000000000) (-3119387099/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6577816537/10000000000) (1873899631/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-995533999/10000000000) (-10124971/125000000) hM hI2 (by norm_num)
  have f3 := icmul (185142327/500000000) (265475733/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3140202489/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (4788285983/10000000000) := isub (3140202489/10000000000) (4788285983/10000000000) (isub (7387814217/10000000000) (8491132523/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1164347373/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3140202489/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (9/20) (1451135/2097152) (1164347373/2000000000) (3140202489/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx15 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/20) ≤ t) (h4 : t ≤ (1/2)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (1/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (326767/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/1048576) := imul_nn (326767/1048576) (363409/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (337/1024) (18321/1048576) (by norm_num) hx2
  have hc2 : (4702708661/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (380792003/400000000) := cos_encl2 _ (337/1024) (isub (4702708661/5000000000) (380792003/400000000) (imul_nn (1182735807/1250000000) (9463330941/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-28234567/5000000000) (28234567/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3066090209/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1698637613/5000000000) := sin_encl2 _ (337/1024) (iadd (3066090209/10000000000) (1698637613/5000000000) (imul_nn (403929507/1250000000) (3231929379/10000000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-165345847/10000000000) (165345847/10000000000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3254061791/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (841439597/1250000000) := imul_nn (3254061791/5000000000) (841439597/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2121595811/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2402236917/10000000000) := imul_nn (2121595811/10000000000) (2402236917/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8254061791/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2091439597/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2121595811/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2402236917/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (259195/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (288133/524288) := imul_nn (259195/524288) (288133/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1069/2048) (14469/524288) (by norm_num) hx3
  have hc3 : (68219791/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8805971493/10000000000) := cos_encl2 _ (1069/2048) (isub (68219791/80000000) (8805971493/10000000000) (imul_nn (4332536093/5000000000) (4334186591/5000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-137598311/10000000000) (137598311/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1186196827/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5225135589/10000000000) := sin_encl2 _ (1069/2048) (iadd (1186196827/2500000000) (5225135589/10000000000) (imul_nn (1246003027/2500000000) (4985910789/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-299031/12500000) (299031/12500000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4757180431/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (635516437/1250000000) := imul_nn (4757180431/10000000000) (635516437/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2646951449/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (37709179/125000000) := imul_nn (2646951449/10000000000) (37709179/125000000) hp3 hs3 (by norm_num)
  have hS3 : (21265304013/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1363478017/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (238427363/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5418971237/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1363478017/1250000000) (-1246013907/1250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2145846267/10000000000) (2709485619/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (14271541293/10000000000) (1906549311/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (172173857/312500000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (7993768851/10000000000) := iadd (172173857/312500000) (7993768851/10000000000) (iadd (-8761977869/10000000000) (-7258625637/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1913877361/2000000000) (1363478017/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2709485619/10000000000) (-139703533/625000000) hM hI3 (by norm_num)
  have f3 := icmul (7940854347/10000000000) (113127537/125000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2754440373/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (354778463/625000000) := isub (2754440373/10000000000) (354778463/625000000) (isub (11804643333/10000000000) (2723461951/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (172173857/312500000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2754440373/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (1/2) (9686333/16777216) (172173857/312500000) (2754440373/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx16 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/20) ≤ t) (h4 : t ≤ (1/2)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (1/2) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (326767/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/1048576) := imul_nn (326767/1048576) (363409/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (337/1024) (18321/1048576) (by norm_num) hx2
  have hc2 : (4702708661/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (380792003/400000000) := cos_encl2 _ (337/1024) (isub (4702708661/5000000000) (380792003/400000000) (imul_nn (1182735807/1250000000) (9463330941/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-28234567/5000000000) (28234567/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3066090209/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1698637613/5000000000) := sin_encl2 _ (337/1024) (iadd (3066090209/10000000000) (1698637613/5000000000) (imul_nn (403929507/1250000000) (3231929379/10000000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-165345847/10000000000) (165345847/10000000000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1273733531/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3293637057/5000000000) := imul_nn (1273733531/2000000000) (3293637057/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2076134303/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (587690471/2500000000) := imul_nn (2076134303/10000000000) (587690471/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3273733531/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8293637057/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2076134303/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (587690471/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7775284741/10000000000) (-7161292099/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (233565109/2500000000) (587690471/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (1273733531/1000000000) (3293637057/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1179262201/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7188637071/10000000000) := iadd (1179262201/2000000000) (7188637071/10000000000) (iadd (-1368204861/2000000000) (-5985911157/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1841475111/2500000000) (8293637057/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-550959817/5000000000) (-908308757/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (2076134303/5000000000) (587690471/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3572685433/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1048657617/2000000000) := isub (3572685433/10000000000) (1048657617/2000000000) (isub (8274209201/10000000000) (9395556691/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1179262201/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3572685433/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (1/2) (1451135/2097152) (1179262201/2000000000) (3572685433/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx17 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2/5) ≤ t) (h4 : t ≤ (1/2)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (1/2) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (145363/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (181805/524288) := imul_nn (145363/524288) (181805/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (639/2048) (18221/524288) (by norm_num) hx2
  have hc2 : (9404746883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4811932293/5000000000) := cos_encl2 _ (639/2048) (isub (9404746883/10000000000) (4811932293/5000000000) (imul_nn (4755715979/5000000000) (9517179511/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-4267403/400000000) (4267403/400000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2737126447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17002483/50000000) := sin_encl2 _ (639/2048) (iadd (2737126447/10000000000) (17002483/50000000) (imul_nn (613576919/2000000000) (767434613/2500000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-82689537/2500000000) (82689537/2500000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3049111193/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1629146799/2500000000) := imul_nn (3049111193/5000000000) (1629146799/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (887403243/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (460514223/2000000000) := imul_nn (887403243/5000000000) (460514223/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (8049111193/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4129146799/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (887403243/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (460514223/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (230149/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (287995/524288) := imul_nn (230149/524288) (287995/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (253/512) (28923/524288) (by norm_num) hx3
  have hc3 : (852872999/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4532702999/5000000000) := cos_encl2 _ (253/512) (isub (852872999/1000000000) (4532702999/5000000000) (imul_nn (2197592459/2500000000) (1100470769/1250000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-130819923/5000000000) (130819923/5000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4249864967/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2614211623/5000000000) := sin_encl2 _ (253/512) (iadd (4249864967/10000000000) (2614211623/5000000000) (imul_nn (1183883921/2500000000) (4742752529/10000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-485670717/10000000000) (485670717/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1073058593/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2443299441/5000000000) := imul_nn (1073058593/2500000000) (2443299441/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (213881979/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (563663827/2000000000) := imul_nn (213881979/1000000000) (563663827/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (10195228379/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10701593039/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (978406569/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (20483561/40000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-936389391/1000000000) (-1911605321/2500000000) hM hS3 (by norm_num)
  have e2 := imul_nn (156545051/1000000000) (20483561/80000000) hT hI3 (by norm_num)
  have e3 := icmul (3219175779/2500000000) (7329898323/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1269564929/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (9573820487/10000000000) := iadd (1269564929/2500000000) (9573820487/10000000000) (iadd (-38992217/50000000) (-5085976159/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8156182703/10000000000) (10701593039/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-448077897/2000000000) (-1467609853/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (641645937/1000000000) (1690991481/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1168835151/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3262761577/5000000000) := isub (1168835151/10000000000) (3262761577/5000000000) (isub (2405948139/2500000000) (3235495631/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1269564929/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1168835151/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (1/2) (4521779/8388608) (1269564929/2500000000) (1168835151/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx18 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1/2) ≤ t) (h4 : t ≤ (11/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (11/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (181565/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/524288) := imul_nn (181565/524288) (199875/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (745/2048) (9155/524288) (by norm_num) hx2
  have hc2 : (9282068949/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1175968953/1250000000) := cos_encl2 _ (745/2048) (isub (9282068949/10000000000) (1175968953/1250000000) (imul_nn (2336049471/2500000000) (9345622689/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-12425787/2000000000) (12425787/2000000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1697131263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1860593661/5000000000) := sin_encl2 _ (745/2048) (iadd (1697131263/5000000000) (1860593661/5000000000) (imul_nn (3557453703/10000000000) (711599229/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-163191177/10000000000) (163191177/10000000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1605693021/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3326143269/5000000000) := imul_nn (1605693021/2500000000) (3326143269/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1174338109/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (263127741/1000000000) := imul_nn (1174338109/5000000000) (263127741/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (4105693021/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8326143269/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1174338109/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (263127741/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (575755/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (633589/1048576) := imul_nn (575755/1048576) (633589/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1181/2048) (28917/1048576) (by norm_num) hx3
  have hc3 : (4114667907/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8533242453/10000000000) := cos_encl2 _ (1181/2048) (isub (4114667907/5000000000) (8533242453/10000000000) (imul_nn (837969531/1000000000) (8382882957/10000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-18794937/1250000000) (18794937/1250000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (40773601/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5683450429/10000000000) := sin_encl2 _ (1181/2048) (iadd (40773601/78125000) (5683450429/10000000000) (imul_nn (5450199047/10000000000) (545227231/1000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-231178119/10000000000) (231178119/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4590859599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (985334253/2000000000) := imul_nn (4590859599/10000000000) (985334253/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (582301971/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3281342593/10000000000) := imul_nn (582301971/2000000000) (3281342593/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (21013631683/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21578957803/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5260186073/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5912620003/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (726817/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799967/1048576) := imul_nn (726817/1048576) (799967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1491/2048) (36575/1048576) (by norm_num) hx4
  have hc4 : (1445649651/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3848489879/5000000000) := cos_encl2 _ (1491/2048) (isub (1445649651/2000000000) (3848489879/5000000000) (imul_nn (7460343451/10000000000) (3732442281/5000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-58023799/2500000000) (58023799/2500000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (6389555901/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6914363593/10000000000) := sin_encl2 _ (1491/2048) (iadd (6389555901/10000000000) (6914363593/10000000000) (imul_nn (6649935839/10000000000) (1330796731/2000000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-130189969/5000000000) (130189969/5000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1730448013/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3848490797/10000000000) := imul_nn (1730448013/5000000000) (3848490797/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1529664439/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3457182621/10000000000) := imul_nn (1529664439/5000000000) (3457182621/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (24474527709/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (127137243/50000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8319514951/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (73201583/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-127137243/100000000) (-11472434863/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (166390299/400000000) (1288347861/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (1730448013/1250000000) (3848490797/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5289617279/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9074919769/10000000000) := iadd (5289617279/10000000000) (9074919769/10000000000) (iadd (-342158673/400000000) (-6319043419/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6118631927/5000000000) (1398509673/1000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-73201583/156250000) (-3899772633/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (1529664439/1250000000) (3457182621/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2308306003/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (643268253/1000000000) := isub (2308306003/10000000000) (643268253/1000000000) (isub (16137036487/10000000000) (9334999021/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5289617279/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2308306003/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (11/20) (4194305/8388608) (5289617279/10000000000) (2308306003/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx19 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1/2) ≤ t) (h4 : t ≤ (11/20)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (11/20) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (181565/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/524288) := imul_nn (181565/524288) (199875/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (745/2048) (9155/524288) (by norm_num) hx2
  have hc2 : (9282068949/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1175968953/1250000000) := cos_encl2 _ (745/2048) (isub (9282068949/10000000000) (1175968953/1250000000) (imul_nn (2336049471/2500000000) (9345622689/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-12425787/2000000000) (12425787/2000000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1697131263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1860593661/5000000000) := sin_encl2 _ (745/2048) (iadd (1697131263/5000000000) (1860593661/5000000000) (imul_nn (3557453703/10000000000) (711599229/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-163191177/10000000000) (163191177/10000000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6285145067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3254870809/5000000000) := imul_nn (6285145067/10000000000) (3254870809/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2298348837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2574894507/10000000000) := imul_nn (2298348837/10000000000) (2574894507/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16285145067/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8254870809/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2298348837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2574894507/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (575755/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (633589/1048576) := imul_nn (575755/1048576) (633589/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1181/2048) (28917/1048576) (by norm_num) hx3
  have hc3 : (4114667907/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8533242453/10000000000) := cos_encl2 _ (1181/2048) (isub (4114667907/5000000000) (8533242453/10000000000) (imul_nn (837969531/1000000000) (8382882957/10000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-18794937/1250000000) (18794937/1250000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (40773601/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5683450429/10000000000) := sin_encl2 _ (1181/2048) (iadd (40773601/78125000) (5683450429/10000000000) (imul_nn (5450199047/10000000000) (545227231/1000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-231178119/10000000000) (231178119/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (554490347/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4760401063/10000000000) := imul_nn (554490347/1250000000) (4760401063/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2813249371/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (158530029/500000000) := imul_nn (2813249371/10000000000) (158530029/500000000) hp3 hs3 (by norm_num)
  have hS3 : (20721067843/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21270142681/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (39934361/78125000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5745495087/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4985189691/5000000000) (-9065467181/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (39934361/156250000) (1580011149/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (1663471041/1250000000) (14281203189/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (117863761/200000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4187879153/5000000000) := iadd (117863761/200000000) (4187879153/5000000000) (iadd (-3707290139/5000000000) (-5905444883/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10360533921/10000000000) (467943139/400000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2693200823/10000000000) (-279540527/1250000000) hM hI3 (by norm_num)
  have f3 := icmul (8439748113/10000000000) (475590087/500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3085056397/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1190406237/2000000000) := isub (3085056397/10000000000) (1190406237/2000000000) (isub (12596858137/10000000000) (7195889649/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (117863761/200000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3085056397/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (11/20) (9359429/16777216) (117863761/200000000) (3085056397/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx20 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (11/20) ≤ t) (h4 : t ≤ (23/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/20) ≤ t ∧ t ≤ (23/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (399749/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (418427/1048576) := imul_nn (399749/1048576) (418427/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (799/2048) (9339/1048576) (by norm_num) hx2
  have hc2 : (9214331681/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1160305369/1250000000) := cos_encl2 _ (799/2048) (isub (9214331681/10000000000) (1160305369/1250000000) (imul_nn (9248203909/10000000000) (2312142681/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-8468057/2500000000) (8468057/2500000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3720626657/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1942759891/5000000000) := sin_encl2 _ (799/2048) (iadd (3720626657/10000000000) (1942759891/5000000000) (imul_nn (3802997799/10000000000) (23769679/62500000) pt42.2 hd2.1 (by norm_num)) (imul_px (-41185571/5000000000) (41185571/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6375900957/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1312735981/2000000000) := imul_nn (6375900957/10000000000) (1312735981/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1287252721/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (549495607/2000000000) := imul_nn (1287252721/5000000000) (549495607/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (16375900957/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3312735981/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1287252721/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (549495607/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (158397/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (165699/262144) := imul_nn (158397/262144) (165699/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (633/1024) (3651/262144) (by norm_num) hx3
  have hc3 : (8067932701/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8230153481/10000000000) := cos_encl2 _ (633/1024) (isub (8067932701/10000000000) (8230153481/10000000000) (imul_nn (1629729579/2000000000) (8149438287/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-40357597/5000000000) (40357597/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1420334117/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (369306281/625000000) := sin_encl2 _ (633/1024) (iadd (1420334117/2500000000) (369306281/625000000) (imul_nn (2897418721/5000000000) (2897699761/5000000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-56750487/5000000000) (56750487/5000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1125204607/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (950336543/2000000000) := imul_nn (1125204607/2500000000) (950336543/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (158470979/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (213219143/625000000) := imul_nn (158470979/500000000) (213219143/625000000) hp3 hs3 (by norm_num)
  have hS3 : (4175343877/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1065768131/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2871962511/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6158984323/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1065768131/1000000000) (-9785962211/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1579579381/5000000000) (1770707993/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (3375613821/2500000000) (2851009629/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (93811449/156250000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (50065637/62500000) := iadd (93811449/156250000) (50065637/62500000) (iadd (-1874630637/2500000000) (-249781849/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11482195661/10000000000) (12256333507/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1539746081/5000000000) (-1346232427/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (475412937/500000000) (639657429/625000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3940141651/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5827566929/10000000000) := isub (3940141651/10000000000) (5827566929/10000000000) (isub (2834932103/2000000000) (15335825669/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (93811449/156250000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3940141651/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (23/40) (9686333/16777216) (93811449/156250000) (3940141651/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx21 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (23/40) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/40) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (3265/8192) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3407/8192) := imul_nn (3265/8192) (3407/8192) hT hL2 (by norm_num)
  have hd2 := dtrig _ (417/1024) (71/8192) (by norm_num) hx2
  have hc2 : (2286889099/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9216554979/10000000000) := cos_encl2 _ (417/1024) (isub (2286889099/2500000000) (9216554979/10000000000) (imul_nn (2295470813/2500000000) (9182228123/10000000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-4290857/1250000000) (4290857/1250000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3880911153/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (404022451/1000000000) := sin_encl2 _ (417/1024) (iadd (3880911153/10000000000) (404022451/1000000000) (imul_nn (3960493453/10000000000) (396064221/1000000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-795823/100000000) (795823/100000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6329695479/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3258545031/5000000000) := imul_nn (6329695479/10000000000) (3258545031/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2685415067/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2856870823/10000000000) := imul_nn (2685415067/10000000000) (2856870823/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16329695479/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8258545031/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2685415067/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2856870823/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (662387/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691341/1048576) := imul_nn (662387/1048576) (691341/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (661/1024) (14477/1048576) (by norm_num) hx3
  have hc3 : (494007677/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8071003213/10000000000) := cos_encl2 _ (661/1024) (isub (494007677/625000000) (8071003213/10000000000) (imul_nn (3993591183/5000000000) (7987943679/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-41529767/5000000000) (41529767/5000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (46134249/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (612632583/1000000000) := sin_encl2 _ (661/1024) (iadd (46134249/78125000) (612632583/1000000000) (imul_nn (6015468163/10000000000) (6016041539/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-110284291/10000000000) (110284291/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1102358653/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2329898619/5000000000) := imul_nn (1102358653/2500000000) (2329898619/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (823574061/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (35370369/100000000) := imul_nn (823574061/2500000000) (35370369/100000000) hp3 hs3 (by norm_num)
  have hS3 : (20739130091/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (211768873/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5979711311/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6393907723/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-211768873/200000000) (-972146723/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3438334003/10000000000) (1918172317/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (3307075959/2500000000) (6989695857/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6078194189/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4047134559/5000000000) := iadd (6078194189/10000000000) (4047134559/5000000000) (iadd (-7150109647/10000000000) (-1471280649/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5962499901/5000000000) (635306619/500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1598476931/5000000000) (-2802989677/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (2470722183/2500000000) (106111107/100000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4116878779/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (602019751/1000000000) := isub (4116878779/10000000000) (602019751/1000000000) (isub (14727989479/10000000000) (7951543121/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6078194189/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4116878779/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (3/5) (9686333/16777216) (6078194189/10000000000) (4116878779/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx22 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (11/20) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/20) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (399493/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (399493/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (51/128) (18299/1048576) (by norm_num) hx2
  have hc2 : (457378631/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1160548829/1250000000) := cos_encl2 _ (51/128) (isub (457378631/500000000) (1160548829/1250000000) (imul_nn (1151909987/1250000000) (2304170839/2500000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-16926819/2500000000) (16926819/2500000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1859176663/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4040630079/10000000000) := sin_encl2 _ (51/128) (iadd (1859176663/5000000000) (4040630079/10000000000) (imul_nn (3879196307/10000000000) (1939893549/5000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-160842981/10000000000) (160842981/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6194073891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (803047669/1250000000) := imul_nn (6194073891/10000000000) (803047669/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1258899831/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2795934549/10000000000) := imul_nn (1258899831/5000000000) (2795934549/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16194073891/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2053047669/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1258899831/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2795934549/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (158397/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (172867/262144) := imul_nn (158397/262144) (172867/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (647/1024) (7235/262144) (by norm_num) hx3
  have hc3 : (1580672521/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1646490867/2000000000) := cos_encl2 _ (647/1024) (isub (1580672521/2000000000) (1646490867/2000000000) (imul_nn (4033185899/5000000000) (4034722571/5000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-163009193/10000000000) (163009193/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5681311731/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6128983841/10000000000) := sin_encl2 _ (647/1024) (iadd (5681311731/10000000000) (6128983841/10000000000) (imul_nn (5904023049/10000000000) (5906272523/10000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-111355659/5000000000) (111355659/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4260210907/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4592601767/10000000000) := imul_nn (4260210907/10000000000) (4592601767/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (765610393/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3419148273/10000000000) := imul_nn (765610393/2500000000) (3419148273/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (10227142399/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21016983119/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2790120617/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3107541411/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4925855419/5000000000) (-8948749599/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1534566339/5000000000) (1864524847/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (12780632721/10000000000) (13777805301/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5998054561/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2139526349/2500000000) := iadd (5998054561/10000000000) (2139526349/2500000000) (iadd (-84782227/125000000) (-1043939981/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5624928319/5000000000) (788136867/625000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2913320073/10000000000) (-2441355539/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (2296831179/2500000000) (10257444819/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1716883679/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6336185229/10000000000) := isub (1716883679/5000000000) (6336185229/10000000000) (isub (13691212177/10000000000) (3104701989/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5998054561/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1716883679/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (3/5) (9359429/16777216) (5998054561/10000000000) (1716883679/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx23 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1/2) ≤ t) (h4 : t ≤ (11/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (11/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (181565/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/524288) := imul_nn (181565/524288) (199875/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (745/2048) (9155/524288) (by norm_num) hx2
  have hc2 : (9282068949/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1175968953/1250000000) := cos_encl2 _ (745/2048) (isub (9282068949/10000000000) (1175968953/1250000000) (imul_nn (2336049471/2500000000) (9345622689/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-12425787/2000000000) (12425787/2000000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1697131263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1860593661/5000000000) := sin_encl2 _ (745/2048) (iadd (1697131263/5000000000) (1860593661/5000000000) (imul_nn (3557453703/10000000000) (711599229/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-163191177/10000000000) (163191177/10000000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6018675607/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (159256277/250000000) := imul_nn (6018675607/10000000000) (159256277/250000000) hp2 hc2 (by norm_num)
  have hi2 : (550226603/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2519719749/10000000000) := imul_nn (550226603/2500000000) (2519719749/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16018675607/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (409256277/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (550226603/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2519719749/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-447624053/625000000) (-750875419/1250000000) hM hS2 (by norm_num)
  have e2 := imul_nn (550226603/5000000000) (692922931/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (6018675607/5000000000) (159256277/125000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1493954893/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (811934467/1000000000) := iadd (1493954893/2500000000) (811934467/1000000000) (iadd (-3030765821/5000000000) (-462115749/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8009337803/10000000000) (4501819047/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1102377391/10000000000) (-805996/9765625) hM hI2 (by norm_num)
  have f3 := icmul (550226603/1250000000) (2519719749/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3795238209/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5704202661/10000000000) := isub (3795238209/10000000000) (5704202661/10000000000) (isub (8834677707/10000000000) (2021203097/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1493954893/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3795238209/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (11/20) (11360321/16777216) (1493954893/2500000000) (3795238209/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx24 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/20) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/20) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (399493/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (399493/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (51/128) (18299/1048576) (by norm_num) hx2
  have hc2 : (457378631/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1160548829/1250000000) := cos_encl2 _ (51/128) (isub (457378631/500000000) (1160548829/1250000000) (imul_nn (1151909987/1250000000) (2304170839/2500000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-16926819/2500000000) (16926819/2500000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1859176663/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4040630079/10000000000) := sin_encl2 _ (51/128) (iadd (1859176663/5000000000) (4040630079/10000000000) (imul_nn (3879196307/10000000000) (1939893549/5000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-160842981/10000000000) (160842981/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5931465549/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6286719911/10000000000) := imul_nn (5931465549/10000000000) (6286719911/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (482210649/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2736023351/10000000000) := imul_nn (482210649/2000000000) (2736023351/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15931465549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16286719911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (482210649/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2736023351/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (158397/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (172867/262144) := imul_nn (158397/262144) (172867/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (647/1024) (7235/262144) (by norm_num) hx3
  have hc3 : (1580672521/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1646490867/2000000000) := cos_encl2 _ (647/1024) (isub (1580672521/2000000000) (1646490867/2000000000) (imul_nn (4033185899/5000000000) (4034722571/5000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-163009193/10000000000) (163009193/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5681311731/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6128983841/10000000000) := sin_encl2 _ (647/1024) (iadd (5681311731/10000000000) (6128983841/10000000000) (imul_nn (5904023049/10000000000) (5906272523/10000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-111355659/5000000000) (111355659/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3977507163/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (554700779/1250000000) := imul_nn (3977507163/10000000000) (554700779/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1429610359/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3303755573/10000000000) := imul_nn (1429610359/5000000000) (3303755573/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2488621589/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20724326143/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5270273963/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1509944731/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-566680793/625000000) (-7465864767/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2898650679/10000000000) (724773471/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (11932521489/10000000000) (1664102337/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (144106987/250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2367705321/2500000000) := iadd (144106987/250000000) (2367705321/2500000000) (iadd (-6168242009/10000000000) (-960499353/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10949934991/10000000000) (6217297843/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-33030041/125000000) (-61761023/312500000) hM hI3 (by norm_num)
  have f3 := icmul (4288831077/5000000000) (9911266719/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (188438813/625000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1624834203/2500000000) := isub (188438813/625000000) (1624834203/2500000000) (isub (12926287727/10000000000) (7538499483/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (144106987/250000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (188438813/625000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (3/5) (4521779/8388608) (144106987/250000000) (188438813/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx25 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (2/5) ≤ t) (h4 : t ≤ (1/2)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (1/2) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (145363/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (181805/524288) := imul_nn (145363/524288) (181805/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (639/2048) (18221/524288) (by norm_num) hx2
  have hc2 : (9404746883/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4811932293/5000000000) := cos_encl2 _ (639/2048) (isub (9404746883/10000000000) (4811932293/5000000000) (imul_nn (4755715979/5000000000) (9517179511/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-4267403/400000000) (4267403/400000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2737126447/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17002483/50000000) := sin_encl2 _ (639/2048) (iadd (2737126447/10000000000) (17002483/50000000) (imul_nn (613576919/2000000000) (767434613/2500000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-82689537/2500000000) (82689537/2500000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2796047327/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6240305473/10000000000) := imul_nn (2796047327/5000000000) (6240305473/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (203438093/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1102474861/5000000000) := imul_nn (203438093/1250000000) (1102474861/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7796047327/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16240305473/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (203438093/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1102474861/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6090114553/10000000000) (-3898023663/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (651001897/10000000000) (1102474861/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (2796047327/2500000000) (6240305473/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1436269163/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (18916137/19531250) := iadd (1436269163/2500000000) (18916137/19531250) (iadd (-339944541/625000000) (-1397774401/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6236837861/10000000000) (8120152737/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-413428073/5000000000) (-203438093/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (203438093/625000000) (1102474861/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2233814603/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1138399879/2000000000) := isub (2233814603/10000000000) (1138399879/2000000000) (isub (6643714047/10000000000) (8947008883/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1436269163/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2233814603/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (1/2) (10878681/16777216) (1436269163/2500000000) (2233814603/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx26 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1/2) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (22713/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (27271/65536) := imul_nn (22713/65536) (27271/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (781/2048) (2279/65536) (by norm_num) hx2
  have hc2 : (228665131/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9411061067/10000000000) := cos_encl2 _ (781/2048) (isub (228665131/250000000) (9411061067/10000000000) (imul_nn (1855205423/2000000000) (1160204899/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-8283/640000) (8283/640000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (424587407/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2022241747/5000000000) := sin_encl2 _ (781/2048) (iadd (424587407/1250000000) (2022241747/5000000000) (imul_nn (185973311/500000000) (372171653/1000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-80691741/2500000000) (80691741/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5679390289/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6102319433/10000000000) := imul_nn (5679390289/10000000000) (6102319433/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2109108271/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (52450473/200000000) := imul_nn (2109108271/10000000000) (52450473/200000000) hp2 hs2 (by norm_num)
  have hS2 : (15679390289/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16102319433/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2109108271/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (52450473/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1509592447/2500000000) (-979961893/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (210910827/2000000000) (157351419/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (5679390289/5000000000) (6102319433/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (254998597/400000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (8878343591/10000000000) := iadd (254998597/400000000) (8878343591/10000000000) (iadd (-4983815653/10000000000) (-133051811/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (979961893/1250000000) (483069583/500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-983446369/10000000000) (-329548167/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (2109108271/5000000000) (52450473/100000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1626872089/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6426621487/10000000000) := isub (1626872089/5000000000) (6426621487/10000000000) (isub (4249395739/5000000000) (10644838029/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (254998597/400000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1626872089/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (11/16) (3/5) (10878681/16777216) (254998597/400000000) (1626872089/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx27 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1/2) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (22713/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (27271/65536) := imul_nn (22713/65536) (27271/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (781/2048) (2279/65536) (by norm_num) hx2
  have hc2 : (228665131/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9411061067/10000000000) := cos_encl2 _ (781/2048) (isub (228665131/250000000) (9411061067/10000000000) (imul_nn (1855205423/2000000000) (1160204899/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-8283/640000) (8283/640000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (424587407/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2022241747/5000000000) := sin_encl2 _ (781/2048) (iadd (424587407/1250000000) (2022241747/5000000000) (imul_nn (185973311/500000000) (372171653/1000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-80691741/2500000000) (80691741/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (21754411/40000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (233744053/400000000) := imul_nn (21754411/40000000) (233744053/400000000) hp2 hc2 (by norm_num)
  have hi2 : (2019688991/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (19619823/78125000) := imul_nn (2019688991/10000000000) (19619823/78125000) hp2 hs2 (by norm_num)
  have hS2 : (61754411/40000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (633744053/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2019688991/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (19619823/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-990225083/2000000000) (-3859650687/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (201968899/2000000000) (1506802407/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (21754411/20000000) (233744053/200000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (346796229/500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (933435437/1000000000) := iadd (346796229/500000000) (933435437/1000000000) (iadd (-98532023/250000000) (-58821207/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (61754411/80000000) (1901232159/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-19619823/250000000) (-504922247/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (2019688991/5000000000) (19619823/39062500) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1600774467/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6251575733/10000000000) := isub (1600774467/5000000000) (6251575733/10000000000) (isub (4112111811/5000000000) (2058190743/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (346796229/500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1600774467/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (3/5) (10417461/16777216) (346796229/500000000) (1600774467/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx28 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/5) ≤ t) (h4 : t ≤ (5/8)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (5/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (435595/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (454261/1048576) := imul_nn (435595/1048576) (454261/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (869/2048) (9333/1048576) (by norm_num) hx2
  have hc2 : (9076199059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9149847559/10000000000) := cos_encl2 _ (869/2048) (isub (9076199059/10000000000) (9149847559/10000000000) (imul_nn (4556421409/5000000000) (45566019/50000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-36643759/10000000000) (36643759/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1008925651/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (209904621/500000000) := sin_encl2 _ (869/2048) (iadd (1008925651/2500000000) (209904621/500000000) (imul_nn (4116815973/10000000000) (4116979051/10000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-81113369/10000000000) (81113369/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6280319427/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3234960391/5000000000) := imul_nn (6280319427/10000000000) (3234960391/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1396261877/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2968500319/10000000000) := imul_nn (1396261877/5000000000) (2968500319/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16280319427/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8234960391/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1396261877/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2968500319/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (691085/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (719987/1048576) := imul_nn (691085/1048576) (719987/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (689/1024) (14451/1048576) (by norm_num) hx3
  have hc3 : (773384517/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7906366177/10000000000) := cos_encl2 _ (689/1024) (isub (773384517/1000000000) (7906366177/10000000000) (imul_nn (1563946867/2000000000) (1955119253/2500000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-17177833/2000000000) (17177833/2000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3061907819/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3169982017/5000000000) := sin_encl2 _ (689/1024) (iadd (3061907819/5000000000) (3169982017/5000000000) (imul_nn (3115796957/5000000000) (3116092879/5000000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-26944569/2500000000) (26944569/2500000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (53930533/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4564743973/10000000000) := imul_nn (53930533/125000000) (4564743973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (683252657/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (366038101/1000000000) := imul_nn (683252657/2000000000) (366038101/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (20594762067/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4206932951/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6208787039/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6628881329/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (218045/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (227139/262144) := imul_nn (218045/262144) (227139/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1739/2048) (4547/262144) (by norm_num) hx4
  have hc4 : (6475225999/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6736644101/10000000000) := cos_encl2 _ (1739/2048) (isub (6475225999/10000000000) (6736644101/10000000000) (imul_nn (330271907/500000000) (165160799/250000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-130212141/10000000000) (130212141/10000000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7391279831/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7621591911/10000000000) := sin_encl2 _ (1739/2048) (iadd (7391279831/10000000000) (7621591911/10000000000) (imul_nn (938233903/1250000000) (3753500259/5000000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-114591393/10000000000) (114591393/10000000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3100347849/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1684161427/5000000000) := imul_nn (3100347849/10000000000) (1684161427/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3538955787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (762159373/2000000000) := imul_nn (3538955787/10000000000) (762159373/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5923777479/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24402987609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4873871413/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5219839097/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2440298761/2000000000) (-11107082773/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1169729139/2000000000) (815599859/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (3100347849/2500000000) (1684161427/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3024271643/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1778201503/2000000000) := iadd (3024271643/5000000000) (1778201503/2000000000) (iadd (-635284811/1000000000) (-4582283901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14217065949/10000000000) (1906483407/1250000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5219839097/10000000000) (-4569254449/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3538955787/2500000000) (762159373/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1771566469/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1263176641/2000000000) := isub (1771566469/5000000000) (1263176641/2000000000) (isub (9393160199/5000000000) (20471706353/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3024271643/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1771566469/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (5/8) (4194305/8388608) (3024271643/5000000000) (1771566469/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx29 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (5/8) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5/8) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (113565/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (118115/262144) := imul_nn (113565/262144) (118115/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (905/2048) (2275/262144) (by norm_num) hx2
  have hc2 : (281311777/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9076544419/10000000000) := cos_encl2 _ (905/2048) (isub (281311777/312500000) (9076544419/10000000000) (imul_nn (9039090439/10000000000) (2259857711/2500000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-1484543/400000000) (1484543/400000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (419791863/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (174199037/400000000) := sin_encl2 _ (905/2048) (iadd (419791863/1000000000) (174199037/400000000) (imul_nn (855273351/2000000000) (21382639/50000000) pt56.2 hd2.1 (by norm_num)) (imul_px (-125517/16000000) (125517/16000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (24331879/39062500) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3209043811/5000000000) := imul_nn (24331879/39062500) (3209043811/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (290476991/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (615886747/2000000000) := imul_nn (290476991/1000000000) (615886747/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (63394379/39062500) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8209043811/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (290476991/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (615886747/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (719629/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (719629/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (717/1024) (14579/1048576) (by norm_num) hx3
  have hc3 : (236151063/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (241773557/312500000) := cos_encl2 _ (717/1024) (isub (236151063/312500000) (241773557/312500000) (imul_nn (152928487/200000000) (764716349/1000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-44795167/5000000000) (44795167/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6336724527/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6549993821/10000000000) := sin_encl2 _ (717/1024) (iadd (6336724527/10000000000) (6549993821/10000000000) (imul_nn (3221523883/5000000000) (3221835291/5000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-106323239/10000000000) (106323239/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4215694287/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4466818207/10000000000) := imul_nn (4215694287/10000000000) (4466818207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3535037733/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (18908209/50000000) := imul_nn (3535037733/10000000000) (18908209/50000000) hp3 hs3 (by norm_num)
  have hS3 : (20444655311/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20884905829/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6439807643/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1372215107/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (908521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944919/1048576) := imul_nn (908521/1048576) (944919/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (905/1024) (18199/1048576) (by norm_num) hx4
  have hc4 : (6207119901/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3238224429/5000000000) := cos_encl2 _ (905/1024) (isub (6207119901/10000000000) (3238224429/5000000000) (imul_nn (3170653381/5000000000) (6342261997/10000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-134186861/10000000000) (134186861/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1905058801/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1960387811/2500000000) := sin_encl2 _ (905/1024) (iadd (1905058801/2500000000) (1960387811/2500000000) (imul_nn (7730310989/10000000000) (7731475459/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-22015157/2000000000) (22015157/2000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (11887913/40000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1619112601/5000000000) := imul_nn (11887913/40000000) (1619112601/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3648579961/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3920776557/10000000000) := imul_nn (3648579961/10000000000) (3920776557/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (23416633561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24123131031/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2522096901/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2695463023/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3015391379/2500000000) (-10976546981/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1576310563/2500000000) (350410193/500000000) hT hI4 (by norm_num)
  have e3 := icmul (11887913/10000000) (1619112601/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (766448717/1250000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (8984557687/10000000000) := iadd (766448717/1250000000) (8984557687/10000000000) (iadd (-89942551/156250000) (-3968343121/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (585415839/400000000) (15680035171/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2695463023/5000000000) (-4728931689/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3648579961/2500000000) (3920776557/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (920305359/2500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6476641373/10000000000) := isub (920305359/2500000000) (6476641373/10000000000) (isub (1210270479/625000000) (21070961217/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (766448717/1250000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (920305359/2500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (13/20) (4194305/8388608) (766448717/1250000000) (920305359/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx30 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/5) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (27241/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29527/65536) := imul_nn (27241/65536) (29527/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (887/2048) (1143/65536) (by norm_num) hx2
  have hc2 : (900208987/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2287466361/2500000000) := cos_encl2 _ (887/2048) (isub (900208987/1000000000) (2287466361/2500000000) (imul_nn (4537643709/5000000000) (1134583487/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-18299387/2500000000) (18299387/2500000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4037972899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2177609919/5000000000) := sin_encl2 _ (887/2048) (iadd (4037972899/10000000000) (2177609919/5000000000) (imul_nn (1049069303/2500000000) (167876621/400000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-158304313/10000000000) (158304313/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3047781753/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6331295963/10000000000) := imul_nn (3047781753/5000000000) (6331295963/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (170888931/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1506808267/5000000000) := imul_nn (170888931/625000000) (1506808267/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8047781753/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16331295963/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (170888931/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1506808267/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (690957/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (690957/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (703/1024) (28915/1048576) (by norm_num) hx3
  have hc3 : (7556814577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (395466547/500000000) := cos_encl2 _ (703/1024) (isub (7556814577/10000000000) (395466547/500000000) (imul_nn (3865801203/5000000000) (7734543111/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-174787829/10000000000) (174787829/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6122826789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6551804399/10000000000) := sin_encl2 _ (703/1024) (iadd (6122826789/10000000000) (6551804399/10000000000) (imul_nn (1584027657/2500000000) (79231507/125000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-213283839/10000000000) (213283839/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4073408433/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (551542799/1250000000) := imul_nn (4073408433/10000000000) (551542799/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1650217431/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (14620101/40000000) := imul_nn (1650217431/5000000000) (14620101/40000000) hp3 hs3 (by norm_num)
  have hS3 : (20168971939/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4148727671/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3017328879/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (833580223/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (871713/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944863/1048576) := imul_nn (871713/1048576) (944863/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (887/1024) (36575/1048576) (by norm_num) hx4
  have hc4 : (620749109/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6742928681/10000000000) := cos_encl2 _ (887/1024) (isub (620749109/1000000000) (6742928681/10000000000) (imul_nn (1294647951/2000000000) (404823751/625000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-53149733/2000000000) (53149733/2000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1477647753/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3922364927/5000000000) := sin_encl2 _ (887/1024) (iadd (1477647753/2000000000) (3922364927/5000000000) (imul_nn (3807083469/5000000000) (7618801681/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-225928173/10000000000) (225928173/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1423073153/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1614263151/5000000000) := imul_nn (1423073153/5000000000) (1614263151/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3387521329/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (234754417/625000000) := imul_nn (3387521329/10000000000) (234754417/625000000) hp4 hs4 (by norm_num)
  have hS4 : (4603023649/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23972164657/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9422179087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1303089057/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11236952183/10000000000) (-1258639279/1250000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1413326863/2500000000) (6776063097/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1423073153/1250000000) (1614263151/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5800940493/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9621054073/10000000000) := iadd (5800940493/10000000000) (9621054073/10000000000) (iadd (-5583644731/10000000000) (-658610227/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13809070947/10000000000) (3895476757/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1221645991/2500000000) (-82444067/200000000) hM hI4 (by norm_num)
  have f3 := icmul (3387521329/2500000000) (234754417/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2906991609/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1729601419/2500000000) := isub (2906991609/10000000000) (1729601419/2500000000) (isub (17931274297/10000000000) (1279280687/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5800940493/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2906991609/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (13/20) (8032961/16777216) (5800940493/10000000000) (2906991609/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx31 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13/20) ≤ t) (h4 : t ≤ (27/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (27/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (235979/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245301/524288) := imul_nn (235979/524288) (245301/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (235/512) (4661/524288) (by norm_num) hx2
  have hc2 : (892528819/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4502207969/5000000000) := cos_encl2 _ (235/512) (isub (892528819/1000000000) (4502207969/5000000000) (imul_nn (4482337463/5000000000) (4482514601/5000000000) pt64.1 hd2.1 (by norm_num)) (imul_px (-2461671/625000000) (2461671/625000000) pt64.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4350502697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2255039361/5000000000) := sin_encl2 _ (235/512) (iadd (4350502697/10000000000) (2255039361/5000000000) (imul_nn (443020317/1000000000) (4430378249/10000000000) pt64.2 hd2.1 (by norm_num)) (imul_px (-79700473/10000000000) (79700473/10000000000) pt64.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (771986991/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (397942817/625000000) := imul_nn (771986991/1250000000) (397942817/625000000) hp2 hc2 (by norm_num)
  have hi2 : (1505175593/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (797277/2500000) := imul_nn (1505175593/5000000000) (797277/2500000) hp2 hs2 (by norm_num)
  have hS2 : (2021986991/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1022942817/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1505175593/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (797277/2500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (388999/524288) := imul_nn (374393/524288) (388999/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1491/2048) (7303/524288) (by norm_num) hx3
  have hc3 : (921434323/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7557570343/10000000000) := cos_encl2 _ (1491/2048) (isub (921434323/1250000000) (7557570343/10000000000) (imul_nn (1492832073/2000000000) (3732442281/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-92685781/10000000000) (92685781/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (409334813/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6757964773/10000000000) := sin_encl2 _ (1491/2048) (iadd (409334813/625000000) (6757964773/10000000000) (imul_nn (3326669063/5000000000) (1330796731/2000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-51990559/5000000000) (51990559/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4112288721/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2181683273/5000000000) := imul_nn (4112288721/10000000000) (2181683273/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1826828991/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1524107/3906250) := imul_nn (1826828991/5000000000) (1524107/3906250) hp3 hs3 (by norm_num)
  have hS3 : (20288184649/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10365225809/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (416500573/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (44317637/62500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (472431/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490641/524288) := imul_nn (472431/524288) (490641/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1881/2048) (9105/524288) (by norm_num) hx4
  have hc4 : (1186309979/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620847517/1000000000) := cos_encl2 _ (1881/2048) (isub (1186309979/2000000000) (620847517/1000000000) (imul_nn (606955483/1000000000) (1214094047/2000000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-27600987/2000000000) (27600987/2000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (196000963/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8052081389/10000000000) := sin_encl2 _ (1881/2048) (iadd (196000963/250000000) (8052081389/10000000000) (imul_nn (7945460791/10000000000) (3973329559/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-105422271/10000000000) (105422271/10000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2840034921/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1552119163/5000000000) := imul_nn (2840034921/10000000000) (1552119163/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (938455529/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (805208331/2000000000) := imul_nn (938455529/2500000000) (805208331/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2312821957/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2979336243/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2604457821/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (444674543/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2979336243/2500000000) (-10841352923/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (3385795167/5000000000) (3751941457/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (2840034921/2500000000) (1552119163/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3107192523/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1815896659/2000000000) := iadd (3107192523/5000000000) (1815896659/2000000000) (iadd (-2572877319/5000000000) (-3337470009/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11744799/7812500) (16088415713/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1389607947/2500000000) (-2441679207/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (938455529/625000000) (805208331/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1906267257/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6631559037/10000000000) := isub (1906267257/5000000000) (6631559037/10000000000) (isub (9958350567/5000000000) (21646847501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3107192523/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1906267257/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (27/40) (4194305/8388608) (3107192523/5000000000) (1906267257/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx32 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (27/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508823/1048576) := imul_nn (490601/1048576) (508823/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (61/128) (9111/1048576) (by norm_num) hx2
  have hc2 : (4422788267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (446281447/500000000) := cos_encl2 _ (61/128) (isub (4422788267/5000000000) (446281447/500000000) (imul_nn (8885435023/10000000000) (8885770451/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-39858489/10000000000) (39858489/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509893109/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1166120473/2500000000) := sin_encl2 _ (61/128) (iadd (4509893109/10000000000) (1166120473/2500000000) (imul_nn (2293550459/5000000000) (4587274083/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-77207809/10000000000) (77207809/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3060369533/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3155687119/5000000000) := imul_nn (3060369533/5000000000) (3155687119/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1560321073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (659657511/2000000000) := imul_nn (1560321073/5000000000) (659657511/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (8060369533/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8155687119/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1560321073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (659657511/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806543/1048576) := imul_nn (777585/1048576) (806543/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1547/2048) (14479/1048576) (by norm_num) hx3
  have hc3 : (1796203533/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1474967111/2000000000) := cos_encl2 _ (1547/2048) (isub (1796203533/2500000000) (1474967111/2000000000) (imul_nn (7279477819/10000000000) (1820042967/2500000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-94663687/10000000000) (94663687/10000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754408777/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3478057611/5000000000) := sin_encl2 _ (1547/2048) (iadd (6754408777/10000000000) (3478057611/5000000000) (imul_nn (3427467607/5000000000) (1371117757/2000000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-100526437/10000000000) (100526437/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4008157361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (532233067/1250000000) := imul_nn (4008157361/10000000000) (532233067/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (3768049217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (502014521/1250000000) := imul_nn (3768049217/10000000000) (502014521/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (20128896427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10284619387/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6888691363/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7314403723/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (981203/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017645/1048576) := imul_nn (981203/1048576) (1017645/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (61/64) (18221/1048576) (by norm_num) hx4
  have hc4 : (1412211837/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5933044877/10000000000) := cos_encl2 _ (61/64) (isub (1412211837/2500000000) (5933044877/10000000000) (imul_nn (231620357/400000000) (57913833/100000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-141661577/10000000000) (141661577/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (805042579/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1650585837/2000000000) := sin_encl2 _ (61/64) (iadd (805042579/1000000000) (1650585837/2000000000) (imul_nn (8151062077/10000000000) (4076146449/5000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-100636287/10000000000) (100636287/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (67616913/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1483261573/5000000000) := imul_nn (67616913/250000000) (1483261573/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1927277927/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4126465577/10000000000) := imul_nn (1927277927/5000000000) (4126465577/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22833572947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9193657/3906250) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10743247217/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (114408693/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5 : (1139051/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1181333/1048576) := imul_nn (1139051/1048576) (1181333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1133/1024) (21141/1048576) (by norm_num) hx5
  have hc5 : (4297248453/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4658693919/10000000000) := cos_encl2 _ (1133/1024) (isub (4297248453/10000000000) (4658693919/10000000000) (imul_nn (179100643/400000000) (4478426297/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-90133811/5000000000) (90133811/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (8849014359/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9031416343/10000000000) := sin_encl2 _ (1133/1024) (iadd (8849014359/10000000000) (9031416343/10000000000) (imul_nn (1117413341/1250000000) (4470561987/5000000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-90292369/10000000000) (90292369/10000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1827521419/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1041716033/5000000000) := imul_nn (1827521419/10000000000) (1041716033/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3763283287/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2019486871/5000000000) := imul_nn (3763283287/10000000000) (2019486871/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (12330547183/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12809596993/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1813316313/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7739921521/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12809596993/10000000000) (-722492999/625000000) hM hS5 (by norm_num)
  have e2 := imul_nn (979190809/1000000000) (1083589013/1000000000) hT hI5 (by norm_num)
  have e3 := icmul (1827521419/2000000000) (1041716033/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (382494887/625000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2423290619/2500000000) := iadd (382494887/625000000) (2423290619/2500000000) (iadd (-3017688903/10000000000) (-361998927/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16646238697/10000000000) (17933435791/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7739921521/10000000000) (-6799936173/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3763283287/2000000000) (2019486871/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (40641327/125000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6856940877/10000000000) := isub (40641327/125000000) (6856940877/10000000000) (isub (2344617487/1000000000) (25071638/9765625) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (382494887/625000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (40641327/125000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (7/10) (3751501/8388608) (382494887/625000000) (40641327/125000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx33 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13/20) ≤ t) (h4 : t ≤ (27/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (27/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (235979/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245301/524288) := imul_nn (235979/524288) (245301/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (235/512) (4661/524288) (by norm_num) hx2
  have hc2 : (892528819/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4502207969/5000000000) := cos_encl2 _ (235/512) (isub (892528819/1000000000) (4502207969/5000000000) (imul_nn (4482337463/5000000000) (4482514601/5000000000) pt64.1 hd2.1 (by norm_num)) (imul_px (-2461671/625000000) (2461671/625000000) pt64.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4350502697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2255039361/5000000000) := sin_encl2 _ (235/512) (iadd (4350502697/10000000000) (2255039361/5000000000) (imul_nn (443020317/1000000000) (4430378249/10000000000) pt64.2 hd2.1 (by norm_num)) (imul_px (-79700473/10000000000) (79700473/10000000000) pt64.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (755444871/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6230651437/10000000000) := imul_nn (755444871/1250000000) (6230651437/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (368230681/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3120771927/10000000000) := imul_nn (368230681/1250000000) (3120771927/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2005444871/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16230651437/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (368230681/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3120771927/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (388999/524288) := imul_nn (374393/524288) (388999/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1491/2048) (7303/524288) (by norm_num) hx3
  have hc3 : (921434323/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7557570343/10000000000) := cos_encl2 _ (1491/2048) (isub (921434323/1250000000) (7557570343/10000000000) (imul_nn (1492832073/2000000000) (3732442281/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-92685781/10000000000) (92685781/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (409334813/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6757964773/10000000000) := sin_encl2 _ (1491/2048) (iadd (409334813/625000000) (6757964773/10000000000) (imul_nn (3326669063/5000000000) (1330796731/2000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-51990559/5000000000) (51990559/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3973503177/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (263506707/625000000) := imul_nn (3973503177/10000000000) (263506707/625000000) hp3 hc3 (by norm_num)
  have hi3 : (3530350757/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1885017499/5000000000) := imul_nn (3530350757/10000000000) (1885017499/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4003412429/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20446758749/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1295239241/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (275632277/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2396104541/2500000000) (-547341543/625000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4209527533/10000000000) (186051787/400000000) hT hI3 (by norm_num)
  have e3 := icmul (11920509531/10000000000) (790520121/625000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (65456189/100000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8542151923/10000000000) := iadd (65456189/100000000) (8542151923/10000000000) (iadd (-5374890631/10000000000) (-4106170013/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6505545197/5000000000) (3450390539/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3230065747/10000000000) (-2833335839/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10591052271/10000000000) (5655052497/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4534321239/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (402535977/625000000) := isub (4534321239/10000000000) (402535977/625000000) (isub (15844426233/10000000000) (17031627903/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (65456189/100000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4534321239/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (27/40) (9359429/16777216) (65456189/100000000) (4534321239/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx34 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508823/1048576) := imul_nn (490601/1048576) (508823/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (61/128) (9111/1048576) (by norm_num) hx2
  have hc2 : (4422788267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (446281447/500000000) := cos_encl2 _ (61/128) (isub (4422788267/5000000000) (446281447/500000000) (imul_nn (8885435023/10000000000) (8885770451/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-39858489/10000000000) (39858489/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509893109/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1166120473/2500000000) := sin_encl2 _ (61/128) (iadd (4509893109/10000000000) (1166120473/2500000000) (imul_nn (2293550459/5000000000) (4587274083/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-77207809/10000000000) (77207809/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2994792003/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6176134373/10000000000) := imul_nn (2994792003/5000000000) (6176134373/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (610754619/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1613805993/5000000000) := imul_nn (610754619/2000000000) (1613805993/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7994792003/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16176134373/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (610754619/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1613805993/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806543/1048576) := imul_nn (777585/1048576) (806543/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1547/2048) (14479/1048576) (by norm_num) hx3
  have hc3 : (1796203533/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1474967111/2000000000) := cos_encl2 _ (1547/2048) (isub (1796203533/2500000000) (1474967111/2000000000) (imul_nn (7279477819/10000000000) (1820042967/2500000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-94663687/10000000000) (94663687/10000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754408777/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3478057611/5000000000) := sin_encl2 _ (1547/2048) (iadd (6754408777/10000000000) (3478057611/5000000000) (imul_nn (3427467607/5000000000) (1371117757/2000000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-100526437/10000000000) (100526437/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (30256923/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4114165889/10000000000) := imul_nn (30256923/78125000) (4114165889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (910220351/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (776115257/2000000000) := imul_nn (910220351/2500000000) (776115257/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (397249403/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10145150131/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6694654499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7108188271/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1188884781/1250000000) (-868983069/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2259445893/5000000000) (497573179/1000000000) hT hI3 (by norm_num)
  have e3 := icmul (90770769/78125000) (12342497667/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (662647197/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8628398767/10000000000) := iadd (662647197/1000000000) (8628398767/10000000000) (iadd (-2496093231/5000000000) (-37140989/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13407167351/10000000000) (1775401273/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3331963253/10000000000) (-2928911343/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (2730661053/2500000000) (2328345771/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4694349839/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (264501169/400000000) := isub (4694349839/10000000000) (264501169/400000000) (isub (8168039347/5000000000) (17535173437/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (662647197/1000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4694349839/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (7/10) (9359429/16777216) (662647197/1000000000) (4694349839/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx35 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/5) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (27241/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29527/65536) := imul_nn (27241/65536) (29527/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (887/2048) (1143/65536) (by norm_num) hx2
  have hc2 : (900208987/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2287466361/2500000000) := cos_encl2 _ (887/2048) (isub (900208987/1000000000) (2287466361/2500000000) (imul_nn (4537643709/5000000000) (1134583487/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-18299387/2500000000) (18299387/2500000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4037972899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2177609919/5000000000) := sin_encl2 _ (887/2048) (iadd (4037972899/10000000000) (2177609919/5000000000) (imul_nn (1049069303/2500000000) (167876621/400000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-158304313/10000000000) (158304313/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (36482073/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6195629153/10000000000) := imul_nn (36482073/62500000) (6195629153/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2618300847/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1474520427/5000000000) := imul_nn (2618300847/10000000000) (1474520427/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (98982073/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16195629153/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2618300847/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1474520427/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (690957/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (690957/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (703/1024) (28915/1048576) (by norm_num) hx3
  have hc3 : (7556814577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (395466547/500000000) := cos_encl2 _ (703/1024) (isub (7556814577/10000000000) (395466547/500000000) (imul_nn (3865801203/5000000000) (7734543111/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-174787829/10000000000) (174787829/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6122826789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6551804399/10000000000) := sin_encl2 _ (703/1024) (iadd (6122826789/10000000000) (6551804399/10000000000) (imul_nn (1584027657/2500000000) (79231507/125000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-213283839/10000000000) (213283839/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (950775183/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4263430423/10000000000) := imul_nn (950775183/2500000000) (4263430423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (770355247/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3531671947/10000000000) := imul_nn (770355247/2500000000) (3531671947/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4910058103/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2557382447/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1139944367/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6480712801/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp72 rp73 h1 h2
  have hx4 : (871713/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944863/1048576) := imul_nn (871713/1048576) (944863/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (887/1024) (36575/1048576) (by norm_num) hx4
  have hc4 : (620749109/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6742928681/10000000000) := cos_encl2 _ (887/1024) (isub (620749109/1000000000) (6742928681/10000000000) (imul_nn (1294647951/2000000000) (404823751/625000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-53149733/2000000000) (53149733/2000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1477647753/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3922364927/5000000000) := sin_encl2 _ (887/1024) (iadd (1477647753/2000000000) (3922364927/5000000000) (imul_nn (3807083469/5000000000) (7618801681/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-225928173/10000000000) (225928173/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (40780119/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (96613983/312500000) := imul_nn (40780119/156250000) (96613983/312500000) hp4 hc4 (by norm_num)
  have hi4 : (3106370691/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (449603211/1250000000) := imul_nn (3106370691/10000000000) (449603211/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (5562540007/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2943838379/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4403046263/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10077538489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10303434327/10000000000) (-834381001/1000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1056731103/2000000000) (3275200009/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (40780119/39062500) (96613983/78125000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1354982913/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1321647479/1250000000) := iadd (1354982913/2500000000) (1321647479/1250000000) (iadd (-1254944703/2500000000) (-224176249/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (834381001/625000000) (15307959571/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4408923089/10000000000) (-3302284697/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3106370691/2500000000) (449603211/312500000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2265077961/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (911424987/1250000000) := isub (2265077961/10000000000) (911424987/1250000000) (isub (16652380713/10000000000) (985844133/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1354982913/2500000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2265077961/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (13/20) (3846195/8388608) (1354982913/2500000000) (2265077961/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx36 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13/20) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2 : (472219/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (472219/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (479/1024) (18277/1048576) (by norm_num) hx2
  have hc2 : (4422897713/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9004337823/10000000000) := cos_encl2 _ (479/1024) (isub (4422897713/5000000000) (9004337823/10000000000) (imul_nn (8924388679/10000000000) (892574457/1000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-78593253/10000000000) (78593253/10000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (435273691/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2332289387/5000000000) := sin_encl2 _ (479/1024) (iadd (435273691/1000000000) (2332289387/5000000000) (imul_nn (901663073/2000000000) (4509000319/10000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-31115691/2000000000) (31115691/2000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5861384691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6097088341/10000000000) := imul_nn (5861384691/10000000000) (6097088341/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2884202523/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (157925821/500000000) := imul_nn (2884202523/10000000000) (157925821/500000000) hp2 hs2 (by norm_num)
  have hS2 : (15861384691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16097088341/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2884202523/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (157925821/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403335/524288) := imul_nn (374393/524288) (403335/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1519/2048) (14471/524288) (by norm_num) hx3
  have hc3 : (287358033/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3779837611/5000000000) := cos_encl2 _ (1519/2048) (isub (287358033/400000000) (3779837611/5000000000) (imul_nn (7370408741/10000000000) (3686608653/5000000000) pt77.1 hd3.1 (by norm_num)) (imul_px (-46614479/2500000000) (46614479/2500000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6549334379/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (869865941/1250000000) := sin_encl2 _ (1519/2048) (iadd (6549334379/10000000000) (869865941/1250000000) (imul_nn (1350568867/2000000000) (1688854393/2500000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-50877489/2500000000) (50877489/2500000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (748346081/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2037476341/5000000000) := imul_nn (748346081/2000000000) (2037476341/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3411193113/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3751126809/10000000000) := imul_nn (3411193113/10000000000) (3751126809/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2450389387/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20172041023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1573848909/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6909643229/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2206316987/2500000000) (-7963765507/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4092007163/10000000000) (4836750261/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (2245038243/2000000000) (6112429023/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (649193043/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (22744607/25000000) := iadd (649193043/1000000000) (22744607/25000000) (iadd (-946652157/2000000000) (-1563507623/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3185506203/2500000000) (14120428717/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3022968913/10000000000) (-2557504477/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10233579339/10000000000) (11253380427/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2023074431/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6909818291/10000000000) := isub (2023074431/5000000000) (6909818291/10000000000) (isub (15299529289/10000000000) (1714339763/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (649193043/1000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2023074431/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (19/32) (7/10) (4521779/8388608) (649193043/1000000000) (2023074431/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx37 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13/20) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2 : (472219/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (472219/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (479/1024) (18277/1048576) (by norm_num) hx2
  have hc2 : (4422897713/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9004337823/10000000000) := cos_encl2 _ (479/1024) (isub (4422897713/5000000000) (9004337823/10000000000) (imul_nn (8924388679/10000000000) (892574457/1000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-78593253/10000000000) (78593253/10000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (435273691/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2332289387/5000000000) := sin_encl2 _ (479/1024) (iadd (435273691/1000000000) (2332289387/5000000000) (imul_nn (901663073/2000000000) (4509000319/10000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-31115691/2000000000) (31115691/2000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (179243353/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5966440447/10000000000) := imul_nn (179243353/312500000) (5966440447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2822400007/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (772708999/2500000000) := imul_nn (2822400007/10000000000) (772708999/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (491743353/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15966440447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2822400007/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (772708999/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-202698951/312500000) (-1475230059/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (458640001/2500000000) (1081792599/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (179243353/156250000) (5966440447/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1704942041/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (32013851/39062500) := iadd (1704942041/2500000000) (32013851/39062500) (iadd (-1162951607/2500000000) (-1868667519/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5114130871/5000000000) (11176508313/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-313913031/2500000000) (-529200001/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (2822400007/5000000000) (772708999/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (638123719/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6787360423/10000000000) := isub (638123719/1250000000) (6787360423/10000000000) (isub (705416359/625000000) (12432160437/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1704942041/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (638123719/1250000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (19/32) (5/8) (7/10) (11116893/16777216) (1704942041/2500000000) (638123719/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx38 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/10) ≤ t) (h4 : t ≤ (29/40)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (29/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (508321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (526943/1048576) := imul_nn (508321/1048576) (526943/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1011/2048) (9311/1048576) (by norm_num) hx2
  have hc2 : (1095457233/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4424078381/5000000000) := cos_encl2 _ (1011/2048) (isub (1095457233/1250000000) (4424078381/5000000000) (imul_nn (4402866863/5000000000) (88060809/100000000) pt82.1 hd2.1 (by norm_num)) (imul_px (-21037931/5000000000) (21037931/5000000000) pt82.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233003571/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4816648269/10000000000) := sin_encl2 _ (1011/2048) (iadd (233003571/500000000) (4816648269/10000000000) (imul_nn (4738266439/10000000000) (18953813/40000000) pt82.2 hd2.1 (by norm_num)) (imul_px (-78195019/10000000000) (78195019/10000000000) pt82.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (121281101/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6256593123/10000000000) := imul_nn (121281101/200000000) (6256593123/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (806139687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3405885457/10000000000) := imul_nn (806139687/2500000000) (3405885457/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (321281101/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16256593123/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (806139687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3405885457/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (806287/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (835185/1048576) := imul_nn (806287/1048576) (835185/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1603/2048) (14449/1048576) (by norm_num) hx3
  have hc3 : (349608409/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3593595617/5000000000) := cos_encl2 _ (1603/2048) (isub (349608409/500000000) (3593595617/5000000000) (imul_nn (3544671573/5000000000) (1772504067/2500000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-48587483/5000000000) (48587483/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6953701049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7149766317/10000000000) := sin_encl2 _ (1603/2048) (iadd (6953701049/10000000000) (7149766317/10000000000) (imul_nn (7051398923/10000000000) (7052068443/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_px (-48848937/5000000000) (48848937/5000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (39006869/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (829905601/2000000000) := imul_nn (39006869/100000000) (829905601/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (969806857/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4127920713/10000000000) := imul_nn (969806857/2500000000) (4127920713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (399294839/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2550765141/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (110996659/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (753380617/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (127193/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (131751/131072) := imul_nn (127193/131072) (131751/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2023/2048) (2279/131072) (by norm_num) hx4
  have hc4 : (5359352203/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5650488771/10000000000) := cos_encl2 _ (2023/2048) (isub (5359352203/10000000000) (5650488771/10000000000) (imul_nn (5504504391/10000000000) (5505336583/10000000000) pt84.1 hd4.1 (by norm_num)) (imul_px (-36288047/2500000000) (36288047/2500000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2062786083/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4221926557/5000000000) := sin_encl2 _ (2023/2048) (iadd (2062786083/2500000000) (4221926557/5000000000) (imul_nn (1043358471/1250000000) (4174064839/5000000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-23930859/2500000000) (23930859/2500000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1283032907/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (141262253/500000000) := imul_nn (1283032907/5000000000) (141262253/500000000) hp4 hc4 (by norm_num)
  have hi4 : (3950660191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1055481891/2500000000) := imul_nn (3950660191/10000000000) (1055481891/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (5632701941/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5807841547/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11054446367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5877866867/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5 : (295207/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (305881/262144) := imul_nn (295207/262144) (305881/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (587/512) (5337/262144) (by norm_num) hx5
  have hc5 : (491318599/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (860494981/2000000000) := cos_encl2 _ (587/512) (isub (491318599/1250000000) (860494981/2000000000) (imul_nn (102902131/250000000) (4116938457/10000000000) pt85.1 hd5.1 (by norm_num)) (imul_px (-2899007/156250000) (2899007/156250000) pt85.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4513758277/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9197039051/10000000000) := sin_encl2 _ (587/512) (iadd (4513758277/5000000000) (9197039051/10000000000) (imul_nn (4555666733/5000000000) (9113222139/10000000000) pt85.2 hd5.1 (by norm_num)) (imul_px (-5238557/625000000) (5238557/625000000) pt85.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (835786223/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1924126019/10000000000) := imul_nn (835786223/5000000000) (1924126019/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (767839237/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2056521249/5000000000) := imul_nn (767839237/2000000000) (2056521249/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2420238021/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25155492207/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1861705319/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1983597029/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (1315157/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1362603/1048576) := imul_nn (1315157/1048576) (1362603/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2615/2048) (23723/1048576) (by norm_num) hx6
  have hc6 : (334998111/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1556899797/5000000000) := cos_encl2 _ (2615/2048) (isub (334998111/1250000000) (1556899797/5000000000) (imul_nn (1448260751/5000000000) (144863149/500000000) pt86.1 hd6.1 (by norm_num)) (imul_px (-108268307/5000000000) (108268307/5000000000) pt86.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1900619643/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1204580391/1250000000) := sin_encl2 _ (2615/2048) (iadd (1900619643/2000000000) (1204580391/1250000000) (imul_nn (9568645939/10000000000) (2392773851/2500000000) pt86.2 hd6.1 (by norm_num)) (imul_px (-16386931/2500000000) (16386931/2500000000) pt86.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (103452107/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1271203779/10000000000) := imul_nn (103452107/1000000000) (1271203779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (917090557/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (6294631/16000000) := imul_nn (917090557/2500000000) (6294631/16000000) hp6 hs6 (by norm_num)
  have hS6 : (157730633/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13213347993/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (928100239/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19802920607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-13213347993/10000000000) (-473191899/400000000) hM hS6 (by norm_num)
  have e2 := imul_nn (6496701673/5000000000) (14357117441/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (310356321/500000000) (3813611337/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5987181773/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (126931783/125000000) := iadd (5987181773/10000000000) (126931783/125000000) (iadd (-219944647/10000000000) (1263659983/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1104114431/625000000) (1915935459/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-618841269/625000000) (-435046987/500000000) hM hI6 (by norm_num)
  have f3 := icmul (2751271671/1250000000) (18883893/8000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1380952193/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3525320763/5000000000) := isub (1380952193/5000000000) (3525320763/5000000000) (isub (6591692659/2500000000) (14530407447/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5987181773/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1380952193/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (29/40) (856159/2097152) (5987181773/10000000000) (1380952193/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx39 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (29/40) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/40) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (263471/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272593/524288) := imul_nn (263471/524288) (272593/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1047/2048) (4561/524288) (by norm_num) hx2
  have hc2 : (4339269809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (273874799/312500000) := cos_encl2 _ (1047/2048) (isub (4339269809/5000000000) (273874799/312500000) (imul_nn (8721101583/10000000000) (8721431603/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-8512393/2000000000) (8512393/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4816451113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968378991/10000000000) := sin_encl2 _ (1047/2048) (iadd (4816451113/10000000000) (4968378991/10000000000) (imul_nn (978464497/2000000000) (4892507619/10000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-18967843/2500000000) (18967843/2500000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (375322317/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (774635093/1250000000) := imul_nn (375322317/625000000) (774635093/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (133310657/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (702635061/2000000000) := imul_nn (133310657/400000000) (702635061/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1000322317/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2024635093/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (133310657/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (702635061/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (52177/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (52177/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1659/2048) (911/65536) (by norm_num) hx3
  have hc3 : (6793206793/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3497623473/5000000000) := cos_encl2 _ (1659/2048) (isub (6793206793/10000000000) (3497623473/5000000000) (imul_nn (430868363/625000000) (6894559931/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-20137403/2000000000) (20137403/2000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7146736319/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7339115337/10000000000) := sin_encl2 _ (1659/2048) (iadd (7146736319/10000000000) (7339115337/10000000000) (imul_nn (7242575921/10000000000) (1448655147/2000000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-47919801/5000000000) (47919801/5000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3789693277/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2019354443/5000000000) := imul_nn (3789693277/10000000000) (2019354443/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3986915077/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1059310363/2500000000) := imul_nn (3986915077/10000000000) (1059310363/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19794850349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2023578963/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3659840751/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7750416757/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1053885/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090371/1048576) := imul_nn (1053885/1048576) (1090371/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1047/1024) (18243/1048576) (by norm_num) hx4
  have hc4 : (5063412569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5361146207/10000000000) := cos_encl2 _ (1047/1024) (isub (5063412569/10000000000) (5361146207/10000000000) (imul_nn (651485617/1250000000) (65158423/125000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-148472367/10000000000) (148472367/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4220976541/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862462359/1000000000) := sin_encl2 _ (1047/1024) (iadd (4220976541/5000000000) (862462359/1000000000) (imul_nn (8532642559/10000000000) (8533934113/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-90689477/10000000000) (90689477/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (606092369/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2680573743/10000000000) := imul_nn (606092369/2500000000) (2680573743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (505252463/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (539039103/1250000000) := imul_nn (505252463/1250000000) (539039103/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (888768793/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22916363373/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5680850603/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12062729581/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5 : (1223523/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1265821/1048576) := imul_nn (1223523/1048576) (1265821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2431/2048) (21149/1048576) (by norm_num) hx5
  have hc5 : (142261699/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (245709041/625000000) := cos_encl2 _ (2431/2048) (isub (142261699/400000000) (245709041/625000000) (imul_nn (233972673/625000000) (3744324363/10000000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-187020293/10000000000) (187020293/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9195135719/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9348062241/10000000000) := sin_encl2 _ (2431/2048) (iadd (9195135719/10000000000) (9348062241/10000000000) (imul_nn (2317663991/2500000000) (2318135499/2500000000) pt92.2 hd5.1 (by norm_num)) (imul_px (-15104049/2000000000) (15104049/2000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1512516119/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1758151461/10000000000) := imul_nn (1512516119/10000000000) (1758151461/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (195524039/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1045145537/2500000000) := imul_nn (195524039/500000000) (1045145537/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2966466993/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12337257417/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7636090993/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16243311729/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (1361847/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1409097/1048576) := imul_nn (1361847/1048576) (1409097/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1353/1024) (23625/1048576) (by norm_num) hx6
  have hc6 : (2250309589/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (671898477/2500000000) := cos_encl2 _ (1353/1024) (isub (2250309589/10000000000) (671898477/2500000000) (imul_nn (1234319191/5000000000) (493853023/2000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-218328793/10000000000) (218328793/10000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9632248637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1949195201/2000000000) := sin_encl2 _ (1353/1024) (iadd (9632248637/10000000000) (1949195201/2000000000) (imul_nn (9687882553/10000000000) (9690342089/10000000000) pt93.2 hd6.1 (by norm_num)) (imul_px (-13908479/2500000000) (13908479/2500000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (217164721/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1097205979/10000000000) := imul_nn (217164721/2500000000) (1097205979/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3718216551/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (79575587/200000000) := imul_nn (3718216551/10000000000) (79575587/200000000) hp6 hs6 (by norm_num)
  have hS6 : (6150098707/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (25771720813/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18990398537/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20222091079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp95 rp96 h1 h2
  have hx7 : (1479209/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1530327/1048576) := imul_nn (1479209/1048576) (1530327/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2939/2048) (25559/1048576) (by norm_num) hx7
  have hc7 : (277825849/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (199340063/1250000000) := cos_encl2 _ (2939/2048) (isub (277825849/2500000000) (199340063/1250000000) (imul_nn (27056219/200000000) (27064259/200000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-120753777/5000000000) (120753777/5000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4936044907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4970501107/5000000000) := sin_encl2 _ (2939/2048) (iadd (4936044907/5000000000) (4970501107/5000000000) (imul_nn (9905074329/10000000000) (9908017699/10000000000) pt94.2 hd7.1 (by norm_num)) (imul_px (-6596903/2000000000) (6596903/2000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (197626009/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (602747923/10000000000) := imul_nn (197626009/5000000000) (602747923/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1755579727/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3757347083/10000000000) := imul_nn (1755579727/5000000000) (3757347083/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12497823423/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (206050537/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22501557991/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11989719081/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-206050537/156250000) (-11716709459/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (16313629543/10000000000) (8992289311/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (1383382063/5000000000) (4219235461/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (5893159301/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (655444039/625000000) := iadd (5893159301/10000000000) (655444039/625000000) (iadd (125055807/400000000) (6267869163/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18121843963/10000000000) (618151611/312500000) hT hS7 (by norm_num)
  have f2 := imul_py (-11989719081/10000000000) (-2636901327/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (12289058089/5000000000) (26301429581/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (236801969/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1438490891/2000000000) := isub (236801969/1000000000) (1438490891/2000000000) (isub (28669449271/10000000000) (31770570633/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5893159301/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (236801969/1000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (17/32) (3/4) (3170597/8388608) (5893159301/10000000000) (236801969/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx40 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/10) ≤ t) (h4 : t ≤ (29/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (29/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (508321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (526943/1048576) := imul_nn (508321/1048576) (526943/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1011/2048) (9311/1048576) (by norm_num) hx2
  have hc2 : (1095457233/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4424078381/5000000000) := cos_encl2 _ (1011/2048) (isub (1095457233/1250000000) (4424078381/5000000000) (imul_nn (4402866863/5000000000) (88060809/100000000) pt82.1 hd2.1 (by norm_num)) (imul_px (-21037931/5000000000) (21037931/5000000000) pt82.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233003571/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4816648269/10000000000) := sin_encl2 _ (1011/2048) (iadd (233003571/500000000) (4816648269/10000000000) (imul_nn (4738266439/10000000000) (18953813/40000000) pt82.2 hd2.1 (by norm_num)) (imul_px (-78195019/10000000000) (78195019/10000000000) pt82.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2967057307/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1224505421/2000000000) := imul_nn (2967057307/5000000000) (1224505421/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (126218519/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (666580857/2000000000) := imul_nn (126218519/400000000) (666580857/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7967057307/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3224505421/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (126218519/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (666580857/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (806287/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (835185/1048576) := imul_nn (806287/1048576) (835185/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1603/2048) (14449/1048576) (by norm_num) hx3
  have hc3 : (349608409/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3593595617/5000000000) := cos_encl2 _ (1603/2048) (isub (349608409/500000000) (3593595617/5000000000) (imul_nn (3544671573/5000000000) (1772504067/2500000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-48587483/5000000000) (48587483/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6953701049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7149766317/10000000000) := sin_encl2 _ (1603/2048) (iadd (6953701049/10000000000) (7149766317/10000000000) (imul_nn (7051398923/10000000000) (7052068443/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_px (-48848937/5000000000) (48848937/5000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3769042701/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4009485607/10000000000) := imul_nn (3769042701/10000000000) (4009485607/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (749661493/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3988607539/10000000000) := imul_nn (749661493/2000000000) (3988607539/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3940631463/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2516501589/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (172594261/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (457594489/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (127193/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (131751/131072) := imul_nn (127193/131072) (131751/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2023/2048) (2279/131072) (by norm_num) hx4
  have hc4 : (5359352203/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5650488771/10000000000) := cos_encl2 _ (2023/2048) (isub (5359352203/10000000000) (5650488771/10000000000) (imul_nn (5504504391/10000000000) (5505336583/10000000000) pt84.1 hd4.1 (by norm_num)) (imul_px (-36288047/2500000000) (36288047/2500000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2062786083/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4221926557/5000000000) := sin_encl2 _ (2023/2048) (iadd (2062786083/2500000000) (4221926557/5000000000) (imul_nn (1043358471/1250000000) (4174064839/5000000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-23930859/2500000000) (23930859/2500000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (614318259/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2705464121/10000000000) := imul_nn (614318259/2500000000) (2705464121/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (75663303/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (101073299/250000000) := imul_nn (75663303/200000000) (101073299/250000000) hp4 hs4 (by norm_num)
  have hS4 : (22160430351/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22837476833/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1068693559/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1420555473/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-5352533633/5000000000) (-4847594139/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7480854913/10000000000) (514951359/625000000) hT hI4 (by norm_num)
  have e3 := icmul (614318259/625000000) (2705464121/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6604879791/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (187317799/200000000) := iadd (6604879791/10000000000) (187317799/200000000) (iadd (-3224212353/10000000000) (-727983267/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3102460249/2000000000) (1034823169/625000000) hT hS4 (by norm_num)
  have f2 := imul_py (-332942689/625000000) (-58444179/125000000) hM hI4 (by norm_num)
  have f3 := icmul (75663303/50000000) (101073299/62500000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (160644309/400000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (843949141/1250000000) := isub (160644309/400000000) (843949141/1250000000) (isub (4037567113/2000000000) (683882929/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6604879791/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (160644309/400000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (29/40) (8032961/16777216) (6604879791/10000000000) (160644309/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx41 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (29/40) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/40) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (263471/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272593/524288) := imul_nn (263471/524288) (272593/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1047/2048) (4561/524288) (by norm_num) hx2
  have hc2 : (4339269809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (273874799/312500000) := cos_encl2 _ (1047/2048) (isub (4339269809/5000000000) (273874799/312500000) (imul_nn (8721101583/10000000000) (8721431603/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-8512393/2000000000) (8512393/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4816451113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968378991/10000000000) := sin_encl2 _ (1047/2048) (iadd (4816451113/10000000000) (4968378991/10000000000) (imul_nn (978464497/2000000000) (4892507619/10000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-18967843/2500000000) (18967843/2500000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (58764787/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1212857991/2000000000) := imul_nn (58764787/100000000) (1212857991/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3261351981/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (343789513/1000000000) := imul_nn (3261351981/10000000000) (343789513/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (158764787/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3212857991/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3261351981/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (343789513/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (52177/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (52177/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1659/2048) (911/65536) (by norm_num) hx3
  have hc3 : (6793206793/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3497623473/5000000000) := cos_encl2 _ (1659/2048) (isub (6793206793/10000000000) (3497623473/5000000000) (imul_nn (430868363/625000000) (6894559931/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-20137403/2000000000) (20137403/2000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7146736319/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7339115337/10000000000) := sin_encl2 _ (1659/2048) (iadd (7146736319/10000000000) (7339115337/10000000000) (imul_nn (7242575921/10000000000) (1448655147/2000000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-47919801/5000000000) (47919801/5000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (732359/2000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1951203261/5000000000) := imul_nn (732359/2000000) (1951203261/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (770472153/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4094238813/10000000000) := imul_nn (770472153/2000000000) (4094238813/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (195382737/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19966696477/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3556856373/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7532133943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (1053885/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090371/1048576) := imul_nn (1053885/1048576) (1090371/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1047/1024) (18243/1048576) (by norm_num) hx4
  have hc4 : (5063412569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5361146207/10000000000) := cos_encl2 _ (1047/1024) (isub (5063412569/10000000000) (5361146207/10000000000) (imul_nn (651485617/1250000000) (65158423/125000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-148472367/10000000000) (148472367/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4220976541/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862462359/1000000000) := sin_encl2 _ (1047/1024) (iadd (4220976541/5000000000) (862462359/1000000000) (imul_nn (8532642559/10000000000) (8533934113/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-90689477/10000000000) (90689477/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1160792079/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (160432899/625000000) := imul_nn (1160792079/5000000000) (160432899/625000000) hp4 hc4 (by norm_num)
  have hi4 : (96766283/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4129485187/10000000000) := imul_nn (96766283/250000000) (4129485187/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10929928929/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22533622861/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5492182033/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1166161913/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10562635717/10000000000) (-2390921953/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7963663947/10000000000) (2186553587/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (1160792079/1250000000) (160432899/156250000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3343682431/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1181279009/1250000000) := iadd (3343682431/5000000000) (1181279009/1250000000) (iadd (-259897177/1000000000) (-102184183/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15848396947/10000000000) (8450108573/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-170824499/312500000) (-2402829639/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (96766283/62500000) (4129485187/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4136115477/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3441997917/5000000000) := isub (4136115477/10000000000) (3441997917/5000000000) (isub (826162249/400000000) (11183300557/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3343682431/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4136115477/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (3/4) (8032961/16777216) (3343682431/5000000000) (4136115477/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx42 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp98 rp99 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt97.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt97.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (600966741/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6138577799/10000000000) := imul_nn (600966741/1000000000) (6138577799/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5425457/15625000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (723714467/2000000000) := imul_nn (5425457/15625000) (723714467/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1600966741/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16138577799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5425457/15625000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (723714467/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt100.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1868891317/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3922443649/10000000000) := imul_nn (1868891317/5000000000) (3922443649/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2082359953/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2172438761/5000000000) := imul_nn (2082359953/5000000000) (2172438761/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4936862511/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2507627681/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3818506193/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7963449857/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp104 rp105 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2329678141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2532682949/10000000000) := imul_nn (2329678141/10000000000) (2532682949/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (168757107/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4397512669/10000000000) := imul_nn (168757107/400000000) (4397512669/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4415425637/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22593704397/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11855940061/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6180481263/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (4943/4096) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (5109/4096) := imul_nn (4943/4096) (5109/4096) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2513/2048) (83/4096) (by norm_num) hx5
  have hc5 : (397335571/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3560941013/10000000000) := cos_encl2 _ (2513/2048) (isub (397335571/1250000000) (3560941013/10000000000) (imul_nn (3369466829/10000000000) (105317461/312500000) pt106.1 hd5.1 (by norm_num)) (imul_px (-190782261/10000000000) (190782261/10000000000) pt106.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2336191219/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2370820359/2500000000) := sin_encl2 _ (2513/2048) (iadd (2336191219/2500000000) (2370820359/2500000000) (imul_nn (2353264167/2500000000) (2353747411/2500000000) pt106.2 hd5.1 (by norm_num)) (imul_px (-4268237/625000000) (4268237/625000000) pt106.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1386247853/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (398125463/2500000000) := imul_nn (1386247853/10000000000) (398125463/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2037660543/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2120527017/5000000000) := imul_nn (2037660543/5000000000) (2120527017/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (11731688019/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24186206249/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15931261147/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (207525207/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3869793/3200000) (-88789631/78125000) hM hS5 (by norm_num)
  have e2 := imul_nn (597422293/500000000) (6433281417/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (1386247853/2000000000) (398125463/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3393291/5000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4731999663/5000000000) := iadd (3393291/5000000) (4731999663/5000000000) (iadd (-28931453/2000000000) (750745033/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4399383007/2500000000) (18744309843/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-207525207/250000000) (-3858352309/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (2037660543/1000000000) (2120527017/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1027241619/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6668712693/10000000000) := isub (1027241619/2500000000) (6668712693/10000000000) (isub (12657118323/5000000000) (27045318123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3393291/5000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1027241619/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (31/40) (3751501/8388608) (3393291/5000000) (1027241619/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx43 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt97.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt97.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2972465559/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3036226601/5000000000) := imul_nn (2972465559/5000000000) (3036226601/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (429361107/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (357959317/1000000000) := imul_nn (429361107/1250000000) (357959317/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7972465559/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8036226601/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (429361107/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (357959317/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt100.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1837084057/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (963921561/2500000000) := imul_nn (1837084057/5000000000) (963921561/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4093839203/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1067732643/2500000000) := imul_nn (4093839203/10000000000) (1067732643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (613096851/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9964069723/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7528728059/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3925261871/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (284969737/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2478412961/10000000000) := imul_nn (284969737/1250000000) (2478412961/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (412852467/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4303283363/10000000000) := imul_nn (412852467/1000000000) (4303283363/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2737357141/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22406552407/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11657252729/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2430761421/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10853173823/10000000000) (-5132544639/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (4371469773/5000000000) (9419200507/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (284969737/312500000) (2478412961/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7008797307/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9067763073/10000000000) := iadd (7008797307/10000000000) (9067763073/10000000000) (iadd (-2110234277/10000000000) (-845888771/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8212071423/5000000000) (4341269529/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5887000317/10000000000) (-85380269/156250000) hM hI4 (by norm_num)
  have f3 := icmul (412852467/250000000) (4303283363/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (467534661/1000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6737979753/10000000000) := isub (467534661/1000000000) (6737979753/10000000000) (isub (10944240031/5000000000) (23252078433/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7008797307/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (467534661/1000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (31/40) (2052215/4194304) (7008797307/10000000000) (467534661/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx44 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp98 rp99 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt115.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (92912639/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6075344407/10000000000) := imul_nn (92912639/156250000) (6075344407/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (894861467/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3723838589/10000000000) := imul_nn (894861467/2500000000) (3723838589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (249162639/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16075344407/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (894861467/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3723838589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3620161543/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (380459309/1000000000) := imul_nn (3620161543/10000000000) (380459309/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (4269025271/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (889353647/2000000000) := imul_nn (4269025271/10000000000) (889353647/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (19566570439/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19879937497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7848471139/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1021325853/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp104 rp105 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (544774649/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (476350059/2000000000) := imul_nn (544774649/2500000000) (476350059/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (860451967/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4477424647/10000000000) := imul_nn (860451967/2000000000) (4477424647/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4349133807/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1391355487/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6075365487/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12648031471/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (1307903/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1350401/1048576) := imul_nn (1307903/1048576) (1350401/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (649/512) (21249/1048576) (by norm_num) hx5
  have hc5 : (2791916637/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1589666501/5000000000) := cos_encl2 _ (649/512) (isub (2791916637/10000000000) (1589666501/5000000000) (imul_nn (23322799/78125000) (2985931367/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_px (-38680327/2000000000) (38680327/2000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9481336611/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4802156891/5000000000) := sin_encl2 _ (649/512) (iadd (9481336611/10000000000) (4802156891/5000000000) (imul_nn (9541845393/10000000000) (1908761/2000000) pt118.2 hd5.1 (by norm_num)) (imul_px (-30254391/5000000000) (30254391/5000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1217575497/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (284368299/2000000000) := imul_nn (1217575497/10000000000) (284368299/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (413488103/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (859036273/2000000000) := imul_nn (413488103/1000000000) (859036273/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5740811133/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23683529287/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4071403001/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4235803209/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2960441161/2500000000) (-1112282157/1000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (12621349303/10000000000) (13554570269/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1217575497/2000000000) (284368299/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6706506/9765625) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4770478087/5000000000) := iadd (6706506/9765625) (4770478087/5000000000) (iadd (779584659/10000000000) (2431748699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1112282157/625000000) (1894682343/1000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4235803209/5000000000) (-3944171657/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (413488103/200000000) (859036273/400000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4208951001/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3372012349/5000000000) := isub (4208951001/10000000000) (3372012349/5000000000) (isub (12842428913/5000000000) (3427303731/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6706506/9765625)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4208951001/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (4/5) (3751501/8388608) (6706506/9765625) (4208951001/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx45 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt115.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2941177013/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6009900959/10000000000) := imul_nn (2941177013/5000000000) (6009900959/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (708177597/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7367451/20000000) := imul_nn (708177597/2000000000) (7367451/20000000) hp2 hs2 (by norm_num)
  have hS2 : (7941177013/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16009900959/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (708177597/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7367451/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3558548853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (149593657/400000000) := imul_nn (3558548853/10000000000) (149593657/400000000) hp3 hc3 (by norm_num)
  have hi3 : (2098184681/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1092771793/2500000000) := imul_nn (2098184681/5000000000) (1092771793/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19440902879/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1234358899/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7737257347/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7866028/9765625) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2132404963/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (291339309/1250000000) := imul_nn (2132404963/10000000000) (291339309/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (526258899/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4381482997/10000000000) := imul_nn (526258899/1250000000) (4381482997/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10786653921/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2760057107/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11947328539/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12436295669/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1069522129/1000000000) (-202249761/200000000) hM hS4 (by norm_num)
  have e2 := imul_nn (9259179617/10000000000) (1243629567/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (2132404963/2500000000) (291339309/312500000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7093578179/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4579703187/5000000000) := iadd (7093578179/10000000000) (4579703187/5000000000) (iadd (-1436041673/10000000000) (-81725757/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16719313577/10000000000) (3532873097/2000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1204766143/2000000000) (-1400077563/2500000000) hM hI4 (by norm_num)
  have f3 := icmul (526258899/312500000) (4381482997/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4793691841/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (855988929/1250000000) := isub (4793691841/10000000000) (855988929/1250000000) (isub (22319623829/10000000000) (118440981/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7093578179/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4793691841/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (4/5) (2052215/4194304) (7093578179/10000000000) (4793691841/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx46 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt97.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt97.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5817543267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (187720019/312500000) := imul_nn (5817543267/10000000000) (187720019/312500000) hp2 hc2 (by norm_num)
  have hi2 : (672257227/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3541033717/10000000000) := imul_nn (672257227/2000000000) (3541033717/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15817543267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (500220019/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (672257227/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3541033717/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt100.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt100.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt100.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt100.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3550168693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3790065119/10000000000) := imul_nn (3550168693/10000000000) (3790065119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (494459539/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2099121137/5000000000) := imul_nn (494459539/1250000000) (2099121137/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (484192799/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19797105727/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7316962447/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7739275991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (436620727/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (485061133/2000000000) := imul_nn (436620727/2000000000) (485061133/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1976744379/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1052768211/2500000000) := imul_nn (1976744379/5000000000) (1052768211/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4310163119/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (173612589/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2254090241/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2390069767/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-520837767/500000000) (-4714240911/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (8452838403/10000000000) (2315380087/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (436620727/500000000) (485061133/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6768497603/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4767130593/5000000000) := iadd (6768497603/10000000000) (4767130593/5000000000) (iadd (-1963916937/10000000000) (-83480737/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1010194481/625000000) (17222368829/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5601726017/10000000000) (-2465411201/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (1976744379/1250000000) (1052768211/625000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2124821361/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3505069907/5000000000) := isub (2124821361/5000000000) (3505069907/5000000000) (isub (10546967049/5000000000) (11412047423/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6768497603/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2124821361/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (31/40) (8032961/16777216) (6768497603/10000000000) (2124821361/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx47 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt115.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt115.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (230252283/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5945162179/10000000000) := imul_nn (230252283/400000000) (5945162179/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3465013917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3644044331/10000000000) := imul_nn (3465013917/10000000000) (3644044331/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (630252283/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15945162179/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3465013917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3644044331/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt116.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (429806433/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3676191899/10000000000) := imul_nn (429806433/1250000000) (3676191899/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2027373091/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2148347139/5000000000) := imul_nn (2027373091/5000000000) (2148347139/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19194758539/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9810677039/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7519760099/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7940738609/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2041997983/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2280772051/10000000000) := imul_nn (2041997983/10000000000) (2280772051/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (161263119/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4287596821/10000000000) := imul_nn (161263119/400000000) (4287596821/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10618378261/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21902126129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5775669037/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1222833543/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp119 rp120 h1 h2
  have hx5 : (1307903/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1350401/1048576) := imul_nn (1307903/1048576) (1350401/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (649/512) (21249/1048576) (by norm_num) hx5
  have hc5 : (2791916637/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1589666501/5000000000) := cos_encl2 _ (649/512) (isub (2791916637/10000000000) (1589666501/5000000000) (imul_nn (23322799/78125000) (2985931367/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_px (-38680327/2000000000) (38680327/2000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9481336611/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4802156891/5000000000) := sin_encl2 _ (649/512) (iadd (9481336611/10000000000) (4802156891/5000000000) (imul_nn (9541845393/10000000000) (1908761/2000000) pt118.2 hd5.1 (by norm_num)) (imul_px (-30254391/5000000000) (30254391/5000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (112909799/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1352098511/10000000000) := imul_nn (112909799/1000000000) (1352098511/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3834411807/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4084497709/10000000000) := imul_nn (3834411807/10000000000) (4084497709/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1397865907/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18167363/7812500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15385749881/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16312833139/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-54502089/50000000) (-9785061349/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11923956157/10000000000) (815641657/625000000) hT hI5 (by norm_num)
  have e3 := icmul (112909799/200000000) (1352098511/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6669028307/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5012848859/5000000000) := iadd (6669028307/10000000000) (5012848859/5000000000) (iadd (1023538357/10000000000) (3265205163/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8666768623/5000000000) (18167363/9765625) hT hS5 (by norm_num)
  have f2 := imul_py (-3823320267/5000000000) (-1682816393/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (3834411807/2000000000) (4084497709/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3642314273/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7077961211/10000000000) := isub (3642314273/10000000000) (7077961211/10000000000) (isub (12032401409/5000000000) (13125010123/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6669028307/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3642314273/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (4/5) (7134971/16777216) (6669028307/10000000000) (3642314273/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx48 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (7/10) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2 : (254291/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (254291/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1029/2048) (9133/524288) (by norm_num) hx2
  have hc2 : (8678876999/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8847982771/10000000000) := cos_encl2 _ (1029/2048) (isub (8678876999/10000000000) (8847982771/10000000000) (imul_nn (4381382509/5000000000) (273877961/312500000) pt121.1 hd2.1 (by norm_num)) (imul_px (-83888019/10000000000) (83888019/10000000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (932453373/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968335343/10000000000) := sin_encl2 _ (1029/2048) (iadd (932453373/2000000000) (4968335343/10000000000) (imul_nn (192597431/400000000) (4815666433/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_px (-15266891/1000000000) (15266891/1000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (575078151/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5991215973/10000000000) := imul_nn (575078151/1000000000) (5991215973/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (772325673/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3364198467/10000000000) := imul_nn (772325673/2500000000) (3364198467/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1575078151/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15991215973/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (772325673/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3364198467/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3 : (50385/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (50385/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1631/2048) (1807/65536) (by norm_num) hx3
  have hc3 : (849148113/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3595020101/5000000000) := cos_encl2 _ (1631/2048) (isub (849148113/1250000000) (3595020101/5000000000) (imul_nn (109223179/156250000) (139858833/200000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-24637319/1250000000) (24637319/1250000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6952809093/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7341153969/10000000000) := sin_encl2 _ (1631/2048) (iadd (6952809093/10000000000) (7341153969/10000000000) (imul_nn (7145622899/10000000000) (7148340163/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_px (-96406903/5000000000) (96406903/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3538201627/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3875705337/10000000000) := imul_nn (3538201627/10000000000) (3875705337/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3621341211/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3957161409/10000000000) := imul_nn (3621341211/10000000000) (3957161409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (19288983137/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1986692131/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6710643903/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1830339969/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4 : (1017165/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090227/1048576) := imul_nn (1017165/1048576) (1090227/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1029/1024) (36531/1048576) (by norm_num) hx4
  have hc4 : (1266136113/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5655944331/10000000000) := cos_encl2 _ (1029/1024) (isub (1266136113/2500000000) (5655944331/10000000000) (imul_nn (267930871/500000000) (5361871363/10000000000) pt123.1 hd4.1 (by norm_num)) (imul_px (-36759121/1250000000) (36759121/1250000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8249068321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8627791883/10000000000) := sin_encl2 _ (1029/1024) (iadd (8249068321/10000000000) (8627791883/10000000000) (imul_nn (8435868823/10000000000) (8440991381/10000000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-93400251/5000000000) (93400251/5000000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (111182677/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2593262769/10000000000) := imul_nn (111182677/500000000) (2593262769/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (905464951/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3955861331/10000000000) := imul_nn (905464951/2500000000) (3955861331/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21512636677/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22460184079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10332503707/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11277221207/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1965266107/2000000000) (-174790173/200000000) hM hS4 (by norm_num)
  have e2 := imul_nn (3616376297/5000000000) (4228957953/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (111182677/125000000) (2593262769/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6301036219/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2522864583/2500000000) := iadd (6301036219/10000000000) (2522864583/2500000000) (iadd (-2593577941/10000000000) (-35199093/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15058845673/10000000000) (842256903/500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4933784279/10000000000) (-419757963/1000000000) hM hI4 (by norm_num)
  have f3 := icmul (905464951/625000000) (3955861331/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3432979979/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (7291483123/10000000000) := isub (3432979979/10000000000) (7291483123/10000000000) (isub (19256425303/10000000000) (21778922339/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6301036219/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3432979979/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (19/32) (3/4) (3846195/8388608) (6301036219/10000000000) (3432979979/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx49 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/10) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2 : (254291/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (254291/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1029/2048) (9133/524288) (by norm_num) hx2
  have hc2 : (8678876999/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8847982771/10000000000) := cos_encl2 _ (1029/2048) (isub (8678876999/10000000000) (8847982771/10000000000) (imul_nn (4381382509/5000000000) (273877961/312500000) pt121.1 hd2.1 (by norm_num)) (imul_px (-83888019/10000000000) (83888019/10000000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (932453373/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968335343/10000000000) := sin_encl2 _ (1029/2048) (iadd (932453373/2000000000) (4968335343/10000000000) (imul_nn (192597431/400000000) (4815666433/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_px (-15266891/1000000000) (15266891/1000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5627554113/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5862836703/10000000000) := imul_nn (5627554113/10000000000) (5862836703/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1511552651/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1646055353/5000000000) := imul_nn (1511552651/5000000000) (1646055353/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15627554113/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15862836703/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1511552651/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1646055353/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3 : (50385/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (50385/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1631/2048) (1807/65536) (by norm_num) hx3
  have hc3 : (849148113/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3595020101/5000000000) := cos_encl2 _ (1631/2048) (isub (849148113/1250000000) (3595020101/5000000000) (imul_nn (109223179/156250000) (139858833/200000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-24637319/1250000000) (24637319/1250000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6952809093/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7341153969/10000000000) := sin_encl2 _ (1631/2048) (iadd (6952809093/10000000000) (7341153969/10000000000) (imul_nn (7145622899/10000000000) (7148340163/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_px (-96406903/5000000000) (96406903/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3418790579/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (149796167/400000000) := imul_nn (3418790579/10000000000) (149796167/400000000) hp3 hc3 (by norm_num)
  have hi3 : (1749562139/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1911805593/5000000000) := imul_nn (1749562139/5000000000) (1911805593/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4761586173/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9803870439/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (326111479/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1778930473/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1991411183/2500000000) (-7142379259/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2282780353/5000000000) (5336791419/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (10256371737/10000000000) (449388501/400000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6856287711/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1885824937/2000000000) := iadd (6856287711/10000000000) (1885824937/2000000000) (iadd (-1700042013/5000000000) (-2821231/15625000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3333110321/2500000000) (14705805659/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2890762019/10000000000) (-611459023/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (5248686417/5000000000) (5735416779/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2153721909/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1774798711/2500000000) := isub (2153721909/5000000000) (1774798711/2500000000) (isub (15408474/9765625) (8798283839/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6856287711/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2153721909/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (19/32) (5/8) (3/4) (8738347/16777216) (6856287711/10000000000) (2153721909/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx50 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3/4) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2 : (272473/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290727/524288) := imul_nn (272473/524288) (290727/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (275/512) (9127/524288) (by norm_num) hx2
  have hc2 : (4250770043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8680983423/10000000000) := cos_encl2 _ (275/512) (isub (4250770043/5000000000) (8680983423/10000000000) (imul_nn (4295305403/5000000000) (8591912703/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_px (-139173/15625000) (139173/15625000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1241549709/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2633058267/5000000000) := sin_encl2 _ (275/512) (iadd (1241549709/2500000000) (2633058267/5000000000) (imul_nn (127894251/250000000) (511654533/1000000000) pt128.2 hd2.1 (by norm_num)) (imul_px (-37392801/2500000000) (37392801/2500000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5633274851/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (734767007/1250000000) := imul_nn (5633274851/10000000000) (734767007/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (102834173/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1782917209/5000000000) := imul_nn (102834173/312500000) (1782917209/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15633274851/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1984767007/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (102834173/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1782917209/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp78 rp79 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921873/1048576) := imul_nn (863983/1048576) (921873/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (109/128) (28945/1048576) (by norm_num) hx3
  have hc3 : (6377906009/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1698938319/2500000000) := cos_encl2 _ (109/128) (isub (6377906009/10000000000) (1698938319/2500000000) (imul_nn (3292787317/5000000000) (6588084651/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-1661349/80000000) (1661349/80000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (733838269/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7704965281/10000000000) := sin_encl2 _ (109/128) (iadd (733838269/1000000000) (7704965281/10000000000) (imul_nn (3760120429/5000000000) (7523107113/10000000000) pt129.2 hd3.1 (by norm_num)) (imul_px (-22732271/1250000000) (22732271/1250000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3321905371/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3663169677/10000000000) := imul_nn (3321905371/10000000000) (3663169677/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (955541397/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2076634777/5000000000) := imul_nn (955541397/2500000000) (2076634777/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9477590111/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19541305733/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1778214781/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1929775993/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4 : (272473/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (290727/262144) := imul_nn (272473/262144) (290727/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (275/256) (9127/262144) (by norm_num) hx4
  have hc4 : (139224689/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1267576979/2500000000) := cos_encl2 _ (275/256) (isub (139224689/312500000) (1267576979/2500000000) (imul_nn (2380652593/5000000000) (2382096389/5000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-153057569/5000000000) (153057569/5000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (344839181/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4479027917/5000000000) := sin_encl2 _ (275/256) (iadd (344839181/400000000) (4479027917/5000000000) (imul_nn (2196713299/2500000000) (8792182163/10000000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-165873671/10000000000) (165873671/10000000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1956108633/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1452967/6250000) := imul_nn (1956108633/10000000000) (1452967/6250000) hp4 hc4 (by norm_num)
  have hi4 : (1892576107/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (410728807/1000000000) := imul_nn (1892576107/5000000000) (410728807/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (4182257771/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21866052933/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5449005669/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5913196021/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-9566398159/10000000000) (-8495211097/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (8173508503/10000000000) (4730556817/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (1956108633/2500000000) (1452967/1562500) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1607886219/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10264891337/10000000000) := iadd (1607886219/2500000000) (10264891337/10000000000) (iadd (-174111207/1250000000) (965902537/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15683466641/10000000000) (17492842347/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5174046519/10000000000) (-2213658553/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (1892576107/1250000000) (410728807/250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3681631467/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (752628001/1000000000) := isub (3681631467/10000000000) (752628001/1000000000) (isub (20110783747/10000000000) (11333444433/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1607886219/2500000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3681631467/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (19/32) (4/5) (3846195/8388608) (1607886219/2500000000) (3681631467/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx51 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/4) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2 : (272473/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290727/524288) := imul_nn (272473/524288) (290727/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (275/512) (9127/524288) (by norm_num) hx2
  have hc2 : (4250770043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8680983423/10000000000) := cos_encl2 _ (275/512) (isub (4250770043/5000000000) (8680983423/10000000000) (imul_nn (4295305403/5000000000) (8591912703/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_px (-139173/15625000) (139173/15625000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1241549709/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2633058267/5000000000) := sin_encl2 _ (275/512) (iadd (1241549709/2500000000) (2633058267/5000000000) (imul_nn (127894251/250000000) (511654533/1000000000) pt128.2 hd2.1 (by norm_num)) (imul_px (-37392801/2500000000) (37392801/2500000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (275628269/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5752179853/10000000000) := imul_nn (275628269/500000000) (5752179853/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (644036151/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3489426019/10000000000) := imul_nn (644036151/2000000000) (3489426019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (775628269/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15752179853/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (644036151/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3489426019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921873/1048576) := imul_nn (863983/1048576) (921873/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (109/128) (28945/1048576) (by norm_num) hx3
  have hc3 : (6377906009/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1698938319/2500000000) := cos_encl2 _ (109/128) (isub (6377906009/10000000000) (1698938319/2500000000) (imul_nn (3292787317/5000000000) (6588084651/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-1661349/80000000) (1661349/80000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (733838269/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7704965281/10000000000) := sin_encl2 _ (109/128) (iadd (733838269/1000000000) (7704965281/10000000000) (imul_nn (3760120429/5000000000) (7523107113/10000000000) pt129.2 hd3.1 (by norm_num)) (imul_px (-22732271/1250000000) (22732271/1250000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1604897061/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3539541379/10000000000) := imul_nn (1604897061/5000000000) (3539541379/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1846585509/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2006550439/5000000000) := imul_nn (1846585509/5000000000) (2006550439/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9361179751/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1205732577/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6913351773/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7502526897/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-7837261751/10000000000) (-7020884813/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (5185013829/10000000000) (3001010759/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (4814691183/5000000000) (10618624137/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1744283611/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4799880421/5000000000) := iadd (1744283611/2500000000) (4799880421/5000000000) (iadd (-1326123961/5000000000) (-203772659/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7020884813/5000000000) (7716688493/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-190493847/625000000) (-1296253457/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (5539756527/5000000000) (6019651317/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2297486953/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1850441371/2500000000) := isub (2297486953/5000000000) (1850441371/2500000000) (isub (831713827/500000000) (9240639269/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1744283611/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2297486953/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (19/32) (5/8) (4/5) (8738347/16777216) (1744283611/2500000000) (2297486953/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx52 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3/5) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (218045/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254531/524288) := imul_nn (218045/524288) (254531/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (923/2048) (18243/524288) (by norm_num) hx2
  have hc2 : (8844482549/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4576529619/5000000000) := cos_encl2 _ (923/2048) (isub (8844482549/10000000000) (4576529619/5000000000) (imul_nn (1124505783/1250000000) (9001495523/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_px (-30312743/2000000000) (30312743/2000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1009989737/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4669023613/10000000000) := sin_encl2 _ (923/2048) (iadd (1009989737/2500000000) (4669023613/10000000000) (imul_nn (1088293209/2500000000) (174232389/400000000) pt131.2 hd2.1 (by norm_num)) (imul_px (-4893967/156250000) (4893967/156250000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (274589681/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5935025909/10000000000) := imul_nn (274589681/500000000) (5935025909/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2508526717/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1513743951/5000000000) := imul_nn (2508526717/10000000000) (1513743951/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (774589681/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15935025909/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2508526717/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1513743951/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3 : (690703/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806385/1048576) := imul_nn (690703/1048576) (806385/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (731/1024) (57841/1048576) (by norm_num) hx3
  have hc3 : (718567907/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (247485333/312500000) := cos_encl2 _ (731/1024) (isub (718567907/1000000000) (247485333/312500000) (imul_nn (1886713811/2500000000) (3779177241/5000000000) pt132.1 hd3.1 (by norm_num)) (imul_px (-180588087/5000000000) (180588087/5000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3060362337/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6964546163/10000000000) := sin_encl2 _ (731/1024) (iadd (3060362337/5000000000) (6964546163/10000000000) (imul_nn (1307530933/2000000000) (1636904043/2500000000) pt132.2 hd3.1 (by norm_num)) (imul_px (-416929991/10000000000) (416929991/10000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3376345097/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1992823191/5000000000) := imul_nn (3376345097/10000000000) (1992823191/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1437976741/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3505033243/10000000000) := imul_nn (1437976741/5000000000) (3505033243/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18868138717/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19920672291/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5384480199/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1306504229/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-747025211/1000000000) (-5896293349/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3230688119/10000000000) (2286382401/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (10129035291/10000000000) (5978469573/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (58894713/100000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (10633410599/10000000000) := iadd (58894713/100000000) (10633410599/10000000000) (iadd (-4239563991/10000000000) (-1323528547/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1132088323/1000000000) (3486117651/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-244969543/1000000000) (-841325031/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (4313930223/5000000000) (10515099729/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2488433563/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1941576397/2500000000) := isub (2488433563/10000000000) (1941576397/2500000000) (isub (3250883323/2500000000) (8197083017/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (58894713/100000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2488433563/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (5/8) (11/16) (7/10) (2110859/4194304) (58894713/100000000) (2488433563/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx53 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/5) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (218045/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254531/524288) := imul_nn (218045/524288) (254531/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (923/2048) (18243/524288) (by norm_num) hx2
  have hc2 : (8844482549/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4576529619/5000000000) := cos_encl2 _ (923/2048) (isub (8844482549/10000000000) (4576529619/5000000000) (imul_nn (1124505783/1250000000) (9001495523/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_px (-30312743/2000000000) (30312743/2000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1009989737/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4669023613/10000000000) := sin_encl2 _ (923/2048) (iadd (1009989737/2500000000) (4669023613/10000000000) (imul_nn (1088293209/2500000000) (174232389/400000000) pt131.2 hd2.1 (by norm_num)) (imul_px (-4893967/156250000) (4893967/156250000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1051791913/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5683400491/10000000000) := imul_nn (1051791913/2000000000) (5683400491/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (600543351/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (579826491/2000000000) := imul_nn (600543351/2500000000) (579826491/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3051791913/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15683400491/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (600543351/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (579826491/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2450531327/5000000000) (-3814739891/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (720652021/5000000000) (2029392719/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (1051791913/1000000000) (5683400491/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (3529080259/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (958145381/1000000000) := iadd (3529080259/5000000000) (958145381/1000000000) (iadd (-864939653/2500000000) (-446336793/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9155375739/10000000000) (1372297543/1250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-905978893/10000000000) (-600543351/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (600543351/1250000000) (579826491/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (197882709/500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7080012429/10000000000) := isub (197882709/500000000) (7080012429/10000000000) (isub (975591909/1000000000) (11884359237/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3529080259/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (197882709/500000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (7/10) (10417461/16777216) (3529080259/5000000000) (197882709/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx54 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7/10) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (254291/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (254291/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1029/2048) (9133/524288) (by norm_num) hx2
  have hc2 : (8678876999/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8847982771/10000000000) := cos_encl2 _ (1029/2048) (isub (8678876999/10000000000) (8847982771/10000000000) (imul_nn (4381382509/5000000000) (273877961/312500000) pt121.1 hd2.1 (by norm_num)) (imul_px (-83888019/10000000000) (83888019/10000000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (932453373/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968335343/10000000000) := sin_encl2 _ (1029/2048) (iadd (932453373/2000000000) (4968335343/10000000000) (imul_nn (192597431/400000000) (4815666433/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_px (-15266891/1000000000) (15266891/1000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (538896437/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5737208251/10000000000) := imul_nn (538896437/1000000000) (5737208251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2894935603/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3221567589/10000000000) := imul_nn (2894935603/10000000000) (3221567589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1538896437/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15737208251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2894935603/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3221567589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3 : (50385/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (50385/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1631/2048) (1807/65536) (by norm_num) hx3
  have hc3 : (849148113/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3595020101/5000000000) := cos_encl2 _ (1631/2048) (isub (849148113/1250000000) (3595020101/5000000000) (imul_nn (109223179/156250000) (139858833/200000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-24637319/1250000000) (24637319/1250000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6952809093/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7341153969/10000000000) := sin_encl2 _ (1631/2048) (iadd (6952809093/10000000000) (7341153969/10000000000) (imul_nn (7145622899/10000000000) (7148340163/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_px (-96406903/5000000000) (96406903/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3191923313/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1809258589/5000000000) := imul_nn (3191923313/10000000000) (1809258589/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1633463077/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1847283951/5000000000) := imul_nn (1633463077/5000000000) (1847283951/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18580887683/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19355725429/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6161861757/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6916135491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1814599259/2500000000) (-29032637/50000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4313303229/10000000000) (5187101619/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (9575769939/10000000000) (5427775767/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1657669033/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (10236125753/10000000000) := iadd (1657669033/2500000000) (10236125753/10000000000) (iadd (-2945093807/10000000000) (-619425781/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6503310689/5000000000) (1814599259/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-259355081/1000000000) (-1925581799/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (4900389231/5000000000) (5541851853/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3848499471/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (365478321/500000000) := isub (3848499471/10000000000) (365478321/500000000) (isub (14932203177/10000000000) (8555172441/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1657669033/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3848499471/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (5/8) (11/16) (3/4) (2110859/4194304) (1657669033/2500000000) (3848499471/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx55 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (272473/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290727/524288) := imul_nn (272473/524288) (290727/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (275/512) (9127/524288) (by norm_num) hx2
  have hc2 : (4250770043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8680983423/10000000000) := cos_encl2 _ (275/512) (isub (4250770043/5000000000) (8680983423/10000000000) (imul_nn (4295305403/5000000000) (8591912703/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_px (-139173/15625000) (139173/15625000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1241549709/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2633058267/5000000000) := sin_encl2 _ (275/512) (iadd (1241549709/2500000000) (2633058267/5000000000) (imul_nn (127894251/250000000) (511654533/1000000000) pt128.2 hd2.1 (by norm_num)) (imul_px (-37392801/2500000000) (37392801/2500000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (263942539/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1407230637/2500000000) := imul_nn (263942539/500000000) (1407230637/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1541827853/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (853663711/2500000000) := imul_nn (1541827853/5000000000) (853663711/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (763942539/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3907230637/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1541827853/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (853663711/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921873/1048576) := imul_nn (863983/1048576) (921873/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (109/128) (28945/1048576) (by norm_num) hx3
  have hc3 : (6377906009/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1698938319/2500000000) := cos_encl2 _ (109/128) (isub (6377906009/10000000000) (1698938319/2500000000) (imul_nn (3292787317/5000000000) (6588084651/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-1661349/80000000) (1661349/80000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (733838269/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7704965281/10000000000) := sin_encl2 _ (109/128) (iadd (733838269/1000000000) (7704965281/10000000000) (imul_nn (3760120429/5000000000) (7523107113/10000000000) pt129.2 hd3.1 (by norm_num)) (imul_px (-22732271/1250000000) (22732271/1250000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (749198909/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (53438831/156250000) := imul_nn (749198909/2500000000) (53438831/156250000) hp3 hc3 (by norm_num)
  have hi3 : (3448096161/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1938831247/5000000000) := imul_nn (3448096161/10000000000) (1938831247/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1142227901/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4762251933/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6531751867/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3646158669/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-71433779/100000000) (-1142227901/2000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (48988139/100000000) (5833853871/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (2247596727/2500000000) (160316493/156250000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1686455727/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (5191484959/5000000000) := iadd (1686455727/2500000000) (5191484959/5000000000) (iadd (-561141/2500000) (61357183/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3426683703/2500000000) (7619603093/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1367309501/5000000000) (-1020586229/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (10344288483/10000000000) (5816493741/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1028729947/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1525907341/2000000000) := isub (1028729947/2500000000) (1525907341/2000000000) (isub (1574790727/1000000000) (4493456297/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1686455727/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1028729947/2500000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (5/8) (11/16) (4/5) (2110859/4194304) (1686455727/2500000000) (1028729947/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx56 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/10) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (127193/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145447/262144) := imul_nn (127193/262144) (145447/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1065/2048) (9127/262144) (by norm_num) hx2
  have hc2 : (8499831553/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4425549063/5000000000) := cos_encl2 _ (1065/2048) (isub (8499831553/10000000000) (4425549063/5000000000) (imul_nn (867283493/1000000000) (8678094749/10000000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-173003377/10000000000) (173003377/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233190809/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (263555693/500000000) := sin_encl2 _ (1065/2048) (iadd (233190809/500000000) (263555693/500000000) (imul_nn (2482979583/5000000000) (2484485437/5000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-151071493/5000000000) (151071493/5000000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (631753613/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5495904061/10000000000) := imul_nn (631753613/1250000000) (5495904061/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2773121047/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3272987787/10000000000) := imul_nn (2773121047/10000000000) (3272987787/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1881753613/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15495904061/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2773121047/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3272987787/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-242123501/500000000) (-1881753613/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (485296183/2500000000) (261839023/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (631753613/625000000) (5495904061/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (180169313/250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4923345563/5000000000) := iadd (180169313/250000000) (4923345563/5000000000) (iadd (-362660661/1250000000) (-286279249/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1317227529/1250000000) (12396723249/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-255702171/2500000000) (-693280261/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (2773121047/5000000000) (3272987787/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (4685124919/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7873289839/10000000000) := isub (4685124919/10000000000) (7873289839/10000000000) (isub (11231100493/10000000000) (13419531933/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (180169313/250000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4685124919/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (4/5) (10417461/16777216) (180169313/250000000) (4685124919/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx57 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (2/5) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2 : (145363/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218157/524288) := imul_nn (145363/524288) (218157/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (355/1024) (36397/524288) (by norm_num) hx2
  have hc2 : (4573259087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9640939747/10000000000) := cos_encl2 _ (355/1024) (isub (4573259087/5000000000) (9640939747/10000000000) (imul_nn (1876479463/2000000000) (4702530303/5000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-235879141/10000000000) (235879141/10000000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342083201/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4050685059/10000000000) := sin_encl2 _ (355/1024) (iadd (342083201/1250000000) (4050685059/10000000000) (imul_nn (1694790773/5000000000) (3397769121/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_px (-326457969/5000000000) (326457969/5000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2493586411/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5732538613/10000000000) := imul_nn (2493586411/5000000000) (5732538613/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (186522129/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1204276197/5000000000) := imul_nn (186522129/1250000000) (1204276197/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7493586411/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15732538613/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (186522129/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1204276197/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1966567327/5000000000) (-936698301/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (149217703/2500000000) (1445131437/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (2493586411/2500000000) (5732538613/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (3319040901/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (11036812061/10000000000) := iadd (3319040901/5000000000) (11036812061/10000000000) (iadd (-1668131921/5000000000) (-85653033/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (749358641/1250000000) (294985099/312500000) hT hS2 (by norm_num)
  have f2 := imul_py (-602138099/10000000000) (-186522129/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (186522129/625000000) (1204276197/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1364286469/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7057307203/10000000000) := isub (1364286469/10000000000) (7057307203/10000000000) (isub (6181391257/10000000000) (10041661267/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3319040901/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1364286469/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (7/8) (3/5) (9975795/16777216) (3319040901/5000000000) (1364286469/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx58 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (2/5) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2/5) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2 : (145363/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218157/524288) := imul_nn (145363/524288) (218157/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (355/1024) (36397/524288) (by norm_num) hx2
  have hc2 : (4573259087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9640939747/10000000000) := cos_encl2 _ (355/1024) (isub (4573259087/5000000000) (9640939747/10000000000) (imul_nn (1876479463/2000000000) (4702530303/5000000000) pt136.1 hd2.1 (by norm_num)) (imul_px (-235879141/10000000000) (235879141/10000000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (342083201/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4050685059/10000000000) := sin_encl2 _ (355/1024) (iadd (342083201/1250000000) (4050685059/10000000000) (imul_nn (1694790773/5000000000) (3397769121/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_px (-326457969/5000000000) (326457969/5000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1143314499/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1051352177/2000000000) := imul_nn (1143314499/2500000000) (1051352177/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1368332477/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (11043261/50000000) := imul_nn (1368332477/10000000000) (11043261/50000000) hp2 hs2 (by norm_num)
  have hS2 : (3643314499/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3051352177/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1368332477/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (11043261/50000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1907095111/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (54733299/1000000000) (33129783/250000000) hT hI2 (by norm_num)
  have e3 := icmul (1143314499/1250000000) (1051352177/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (7786753871/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1183871309/1000000000) := iadd (7786753871/10000000000) (1183871309/1000000000) (iadd (-1359762121/10000000000) (33129783/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2914651599/5000000000) (9154056531/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-11043261/400000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (1368332477/5000000000) (11043261/25000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (705999399/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3346736551/5000000000) := isub (705999399/5000000000) (3346736551/5000000000) (isub (2914651599/5000000000) (1178767257/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7786753871/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (705999399/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (7/8) (1) (3/5) (2286961/4194304) (7786753871/10000000000) (705999399/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx59 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3/5) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2 : (218045/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254531/524288) := imul_nn (218045/524288) (254531/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (923/2048) (18243/524288) (by norm_num) hx2
  have hc2 : (8844482549/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4576529619/5000000000) := cos_encl2 _ (923/2048) (isub (8844482549/10000000000) (4576529619/5000000000) (imul_nn (1124505783/1250000000) (9001495523/10000000000) pt131.1 hd2.1 (by norm_num)) (imul_px (-30312743/2000000000) (30312743/2000000000) pt131.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1009989737/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4669023613/10000000000) := sin_encl2 _ (923/2048) (iadd (1009989737/2500000000) (4669023613/10000000000) (imul_nn (1088293209/2500000000) (174232389/400000000) pt131.2 hd2.1 (by norm_num)) (imul_px (-4893967/156250000) (4893967/156250000) pt131.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4822486781/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (680305381/1250000000) := imul_nn (4822486781/10000000000) (680305381/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (110140127/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2776218797/10000000000) := imul_nn (110140127/500000000) (2776218797/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14822486781/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1930305381/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (110140127/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2776218797/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1930305381/5000000000) (-1852810847/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (330420381/2500000000) (971676579/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (4822486781/5000000000) (680305381/625000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1776511081/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (10975428407/10000000000) := iadd (1776511081/2500000000) (10975428407/10000000000) (iadd (-1269464619/5000000000) (90542311/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2223373017/2500000000) (5404855067/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-6940547/100000000) (-275350317/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (110140127/250000000) (2776218797/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3616404791/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3549079877/5000000000) := isub (3616404791/10000000000) (3549079877/5000000000) (isub (1833768477/2000000000) (5751882417/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1776511081/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3616404791/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (7/8) (7/10) (9975795/16777216) (1776511081/2500000000) (3616404791/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx60 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7/10) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2 : (127193/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145447/262144) := imul_nn (127193/262144) (145447/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1065/2048) (9127/262144) (by norm_num) hx2
  have hc2 : (8499831553/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4425549063/5000000000) := cos_encl2 _ (1065/2048) (isub (8499831553/10000000000) (4425549063/5000000000) (imul_nn (867283493/1000000000) (8678094749/10000000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-173003377/10000000000) (173003377/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233190809/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (263555693/500000000) := sin_encl2 _ (1065/2048) (iadd (233190809/500000000) (263555693/500000000) (imul_nn (2482979583/5000000000) (2484485437/5000000000) pt135.2 hd2.1 (by norm_num)) (imul_px (-151071493/5000000000) (151071493/5000000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4634564553/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5262895849/10000000000) := imul_nn (4634564553/10000000000) (5262895849/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2542963/10000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (391777987/1250000000) := imul_nn (2542963/10000000) (391777987/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14634564553/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15262895849/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2542963/10000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (391777987/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3815723963/10000000000) (-1829320569/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (17800741/100000000) (2507379117/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (4634564553/5000000000) (5262895849/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (7233479243/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (5601925123/5000000000) := iadd (7233479243/10000000000) (5601925123/5000000000) (iadd (-2035649863/10000000000) (169514637/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10244195187/10000000000) (305257917/250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-391777987/5000000000) (-2542963/80000000) hM hI2 (by norm_num)
  have f3 := icmul (2542963/5000000) (391777987/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (429361777/1000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3953973327/5000000000) := isub (429361777/1000000000) (3953973327/5000000000) (isub (5281032781/5000000000) (6496936327/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7233479243/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (429361777/1000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (7/8) (4/5) (9975795/16777216) (7233479243/10000000000) (429361777/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx61 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/5) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2 : (218045/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (290883/524288) := imul_nn (218045/524288) (290883/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (497/1024) (36419/524288) (by norm_num) hx2
  have hc2 : (8499708433/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1146146459/1250000000) := cos_encl2 _ (497/1024) (isub (8499708433/10000000000) (1146146459/1250000000) (imul_nn (4411885087/5000000000) (8845109931/10000000000) pt141.1 hd2.1 (by norm_num)) (imul_px (-324061741/10000000000) (324061741/10000000000) pt141.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (807904779/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5279607819/10000000000) := sin_encl2 _ (497/1024) (iadd (807904779/2000000000) (5279607819/10000000000) (imul_nn (2326969111/5000000000) (1166298373/2500000000) pt141.2 hd2.1 (by norm_num)) (imul_px (-614414327/10000000000) (614414327/10000000000) pt141.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4249853203/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4999527459/10000000000) := imul_nn (4249853203/10000000000) (4999527459/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (403952293/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (71968181/250000000) := imul_nn (403952293/2000000000) (71968181/250000000) hp2 hs2 (by norm_num)
  have hS2 : (14249853203/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14999527459/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (403952293/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (71968181/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1874940933/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (1211856879/10000000000) (71968181/312500000) hT hI2 (by norm_num)
  have e3 := icmul (4249853203/5000000000) (4999527459/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (489788897/625000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1230203671/1000000000) := iadd (489788897/625000000) (1230203671/1000000000) (iadd (-331542027/5000000000) (71968181/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8549911921/10000000000) (749976373/625000000) hT hS2 (by norm_num)
  have f2 := imul_py (-71968181/2000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (403952293/1000000000) (71968181/125000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2792457441/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (8319939943/10000000000) := isub (2792457441/10000000000) (8319939943/10000000000) (isub (8549911921/10000000000) (12359462873/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (489788897/625000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2792457441/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (7/8) (1) (4/5) (2286961/4194304) (489788897/625000000) (2792457441/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

-- @@PRELUDE_END
theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  rcases le_total t (2/5) with g1 | g1
  · 
    rcases le_total σ (3/4) with g2 | g2
    · 
      rcases le_total t (1/5) with g3 | g3
      · 
        rcases le_total σ (5/8) with g4 | g4
        · 
          rcases le_total t (1/10) with g5 | g5
          · 
            rcases le_total σ (9/16) with g6 | g6
            · 
              exact bx0 σ t h1 g6 h3 g5
            · 
              exact bx1 σ t g6 g4 h3 g5
          · 
            rcases le_total σ (9/16) with g7 | g7
            · 
              exact bx2 σ t h1 g7 g5 g3
            · 
              exact bx3 σ t g7 g4 g5 g3
        · 
          exact bx4 σ t g4 g2 h3 g3
      · 
        rcases le_total σ (5/8) with g8 | g8
        · 
          rcases le_total t (3/10) with g9 | g9
          · 
            rcases le_total σ (9/16) with g10 | g10
            · 
              exact bx5 σ t h1 g10 g3 g9
            · 
              exact bx6 σ t g10 g8 g3 g9
          · 
            rcases le_total σ (9/16) with g11 | g11
            · 
              rcases le_total t (7/20) with g12 | g12
              · 
                exact bx7 σ t h1 g11 g9 g12
              · 
                rcases le_total σ (17/32) with g13 | g13
                · 
                  exact bx8 σ t h1 g13 g12 g1
                · 
                  exact bx9 σ t g13 g11 g12 g1
            · 
              exact bx10 σ t g11 g8 g9 g1
        · 
          exact bx11 σ t g8 g2 g3 g1
    · 
      exact bx12 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (3/4) with g14 | g14
    · 
      rcases le_total t (3/5) with g15 | g15
      · 
        rcases le_total σ (5/8) with g16 | g16
        · 
          rcases le_total t (1/2) with g17 | g17
          · 
            rcases le_total σ (9/16) with g18 | g18
            · 
              rcases le_total t (9/20) with g19 | g19
              · 
                rcases le_total σ (17/32) with g20 | g20
                · 
                  exact bx13 σ t h1 g20 g1 g19
                · 
                  exact bx14 σ t g20 g18 g1 g19
              · 
                rcases le_total σ (17/32) with g21 | g21
                · 
                  exact bx15 σ t h1 g21 g19 g17
                · 
                  exact bx16 σ t g21 g18 g19 g17
            · 
              exact bx17 σ t g18 g16 g1 g17
          · 
            rcases le_total σ (9/16) with g22 | g22
            · 
              rcases le_total t (11/20) with g23 | g23
              · 
                rcases le_total σ (17/32) with g24 | g24
                · 
                  exact bx18 σ t h1 g24 g17 g23
                · 
                  exact bx19 σ t g24 g22 g17 g23
              · 
                rcases le_total σ (17/32) with g25 | g25
                · 
                  rcases le_total t (23/40) with g26 | g26
                  · 
                    exact bx20 σ t h1 g25 g23 g26
                  · 
                    exact bx21 σ t h1 g25 g26 g15
                · 
                  exact bx22 σ t g25 g22 g23 g15
            · 
              rcases le_total t (11/20) with g27 | g27
              · 
                exact bx23 σ t g22 g16 g17 g27
              · 
                exact bx24 σ t g22 g16 g27 g15
        · 
          rcases le_total t (1/2) with g28 | g28
          · 
            exact bx25 σ t g16 g14 g1 g28
          · 
            rcases le_total σ (11/16) with g29 | g29
            · 
              exact bx26 σ t g16 g29 g28 g15
            · 
              exact bx27 σ t g29 g14 g28 g15
      · 
        rcases le_total σ (5/8) with g30 | g30
        · 
          rcases le_total t (7/10) with g31 | g31
          · 
            rcases le_total σ (9/16) with g32 | g32
            · 
              rcases le_total t (13/20) with g33 | g33
              · 
                rcases le_total σ (17/32) with g34 | g34
                · 
                  rcases le_total t (5/8) with g35 | g35
                  · 
                    exact bx28 σ t h1 g34 g15 g35
                  · 
                    exact bx29 σ t h1 g34 g35 g33
                · 
                  exact bx30 σ t g34 g32 g15 g33
              · 
                rcases le_total σ (17/32) with g36 | g36
                · 
                  rcases le_total t (27/40) with g37 | g37
                  · 
                    exact bx31 σ t h1 g36 g33 g37
                  · 
                    exact bx32 σ t h1 g36 g37 g31
                · 
                  rcases le_total t (27/40) with g38 | g38
                  · 
                    exact bx33 σ t g36 g32 g33 g38
                  · 
                    exact bx34 σ t g36 g32 g38 g31
            · 
              rcases le_total t (13/20) with g39 | g39
              · 
                exact bx35 σ t g32 g30 g15 g39
              · 
                rcases le_total σ (19/32) with g40 | g40
                · 
                  exact bx36 σ t g32 g40 g39 g31
                · 
                  exact bx37 σ t g40 g30 g39 g31
          · 
            rcases le_total σ (9/16) with g41 | g41
            · 
              rcases le_total t (3/4) with g42 | g42
              · 
                rcases le_total σ (17/32) with g43 | g43
                · 
                  rcases le_total t (29/40) with g44 | g44
                  · 
                    exact bx38 σ t h1 g43 g31 g44
                  · 
                    exact bx39 σ t h1 g43 g44 g42
                · 
                  rcases le_total t (29/40) with g45 | g45
                  · 
                    exact bx40 σ t g43 g41 g31 g45
                  · 
                    exact bx41 σ t g43 g41 g45 g42
              · 
                rcases le_total σ (17/32) with g46 | g46
                · 
                  rcases le_total t (31/40) with g47 | g47
                  · 
                    rcases le_total σ (33/64) with g48 | g48
                    · 
                      exact bx42 σ t h1 g48 g42 g47
                    · 
                      exact bx43 σ t g48 g46 g42 g47
                  · 
                    rcases le_total σ (33/64) with g49 | g49
                    · 
                      exact bx44 σ t h1 g49 g47 h4
                    · 
                      exact bx45 σ t g49 g46 g47 h4
                · 
                  rcases le_total t (31/40) with g50 | g50
                  · 
                    exact bx46 σ t g46 g41 g42 g50
                  · 
                    exact bx47 σ t g46 g41 g50 h4
            · 
              rcases le_total t (3/4) with g51 | g51
              · 
                rcases le_total σ (19/32) with g52 | g52
                · 
                  exact bx48 σ t g41 g52 g31 g51
                · 
                  exact bx49 σ t g52 g30 g31 g51
              · 
                rcases le_total σ (19/32) with g53 | g53
                · 
                  exact bx50 σ t g41 g53 g51 h4
                · 
                  exact bx51 σ t g53 g30 g51 h4
        · 
          rcases le_total t (7/10) with g54 | g54
          · 
            rcases le_total σ (11/16) with g55 | g55
            · 
              exact bx52 σ t g30 g55 g15 g54
            · 
              exact bx53 σ t g55 g14 g15 g54
          · 
            rcases le_total σ (11/16) with g56 | g56
            · 
              rcases le_total t (3/4) with g57 | g57
              · 
                exact bx54 σ t g30 g56 g54 g57
              · 
                exact bx55 σ t g30 g56 g57 h4
            · 
              exact bx56 σ t g56 g14 g54 h4
    · 
      rcases le_total t (3/5) with g58 | g58
      · 
        rcases le_total σ (7/8) with g59 | g59
        · 
          exact bx57 σ t g14 g59 g1 g58
        · 
          exact bx58 σ t g59 h2 g1 g58
      · 
        rcases le_total σ (7/8) with g60 | g60
        · 
          rcases le_total t (7/10) with g61 | g61
          · 
            exact bx59 σ t g14 g60 g58 g61
          · 
            exact bx60 σ t g14 g60 g61 h4
        · 
          exact bx61 σ t g60 h2 g58 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re < 1 → |s.im| ≤ (4/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le (abs_nonneg _) h3)

end RB_T080
end EM

#print axioms EM.RB_T080.zeta_ne_zero_rect
