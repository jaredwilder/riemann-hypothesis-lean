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

namespace RB_T100_c18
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

theorem logb8 : (2079441541678901/1000000000000000) ≤ Real.log (((8:ℕ)):ℝ) ∧ Real.log (((8:ℕ)):ℝ) ≤ (2079441541680727/1000000000000000) :=
  log_next 7 (by norm_num) 40 (1945910149054379/1000000000000000) (486477537264051/250000000000000) (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) logb7.1 logb7.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((8075209137/10000000000) ≤ Real.cos (323/512) ∧ Real.cos (323/512) ≤ (4037604569/5000000000)) ∧ ((5898389389/10000000000) ≤ Real.sin (323/512) ∧ Real.sin (323/512) ≤ (589838939/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2701511529/5000000000) ≤ Real.cos (1) ∧ Real.cos (1) ≤ (5403023059/10000000000)) ∧ ((1051838731/1250000000) ≤ Real.sin (1) ∧ Real.sin (1) ≤ (8414709849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1520900261/5000000000) ≤ Real.cos (323/256) ∧ Real.cos (323/256) ≤ (3041800523/10000000000)) ∧ ((4763072789/5000000000) ≤ Real.sin (323/256) ∧ Real.sin (323/256) ≤ (9526145579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((264386129/2500000000) ≤ Real.cos (375/256) ∧ Real.cos (375/256) ≤ (1057544517/10000000000)) ∧ ((4971961373/5000000000) ≤ Real.sin (375/256) ∧ Real.sin (375/256) ≤ (9943922747/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-150067353/2500000000) ≤ Real.cos (835/512) ∧ Real.cos (835/512) ≤ (-600269411/10000000000)) ∧ ((9981967573/10000000000) ≤ Real.sin (835/512) ∧ Real.sin (835/512) ≤ (4990983787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((1005426501/1250000000) ≤ Real.cos (1303/2048) ∧ Real.cos (1303/2048) ≤ (8043412009/10000000000)) ∧ ((2970838403/5000000000) ≤ Real.sin (1303/2048) ∧ Real.sin (1303/2048) ≤ (5941676807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((5332989053/10000000000) ≤ Real.cos (2065/2048) ∧ Real.cos (2065/2048) ≤ (2666494527/5000000000)) ∧ ((8459268747/10000000000) ≤ Real.sin (2065/2048) ∧ Real.sin (2065/2048) ≤ (2114817187/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((1469647673/5000000000) ≤ Real.cos (1303/1024) ∧ Real.cos (1303/1024) ≤ (2939295347/10000000000)) ∧ ((4779135457/5000000000) ≤ Real.sin (1303/1024) ∧ Real.sin (1303/1024) ≤ (1911654183/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((931221479/10000000000) ≤ Real.cos (1513/1024) ∧ Real.cos (1513/1024) ≤ (23280537/250000000)) ∧ ((9956546919/10000000000) ≤ Real.sin (1513/1024) ∧ Real.sin (1513/1024) ≤ (248913673/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-74155073/1000000000) ≤ Real.cos (3369/2048) ∧ Real.cos (3369/2048) ≤ (-741550729/10000000000)) ∧ ((9972467223/10000000000) ≤ Real.sin (3369/2048) ∧ Real.sin (3369/2048) ≤ (1246558403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((-2136761549/10000000000) ≤ Real.cos (1829/1024) ∧ Real.cos (1829/1024) ≤ (-534190387/2500000000)) ∧ ((1953809101/2000000000) ≤ Real.sin (1829/1024) ∧ Real.sin (1829/1024) ≤ (4884522753/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((8057894069/10000000000) ≤ Real.cos (649/1024) ∧ Real.cos (649/1024) ≤ (805789407/1000000000)) ∧ ((5922021881/10000000000) ≤ Real.sin (649/1024) ∧ Real.sin (649/1024) ≤ (2961010941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((5365992301/10000000000) ≤ Real.cos (2057/2048) ∧ Real.cos (2057/2048) ≤ (2682996151/5000000000)) ∧ ((8438372273/10000000000) ≤ Real.sin (2057/2048) ∧ Real.sin (2057/2048) ≤ (4219186137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((2990591071/10000000000) ≤ Real.cos (2595/2048) ∧ Real.cos (2595/2048) ≤ (93455971/312500000)) ∧ ((9542345887/10000000000) ≤ Real.sin (2595/2048) ∧ Real.sin (2595/2048) ≤ (298198309/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((994403031/10000000000) ≤ Real.cos (3013/2048) ∧ Real.cos (3013/2048) ≤ (124300379/1250000000)) ∧ ((9950435297/10000000000) ≤ Real.sin (3013/2048) ∧ Real.sin (3013/2048) ≤ (4975217649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((-668490961/10000000000) ≤ Real.cos (1677/1024) ∧ Real.cos (1677/1024) ≤ (-8356137/125000000)) ∧ ((9977630973/10000000000) ≤ Real.sin (1677/1024) ∧ Real.sin (1677/1024) ≤ (4988815487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((8011382837/10000000000) ≤ Real.cos (657/1024) ∧ Real.cos (657/1024) ≤ (4005691419/5000000000)) ∧ ((5984792813/10000000000) ≤ Real.sin (657/1024) ∧ Real.sin (657/1024) ≤ (2992396407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((525843499/1000000000) ≤ Real.cos (2083/2048) ∧ Real.cos (2083/2048) ≤ (5258434991/10000000000)) ∧ ((8505813391/10000000000) ≤ Real.sin (2083/2048) ∧ Real.sin (2083/2048) ≤ (531613337/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((1418225497/5000000000) ≤ Real.cos (657/512) ∧ Real.cos (657/512) ≤ (567290199/2000000000)) ∧ ((9589293287/10000000000) ≤ Real.sin (657/512) ∧ Real.sin (657/512) ≤ (1198661661/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((809615237/10000000000) ≤ Real.cos (3051/2048) ∧ Real.cos (3051/2048) ≤ (404807619/5000000000)) ∧ ((398686891/400000000) ≤ Real.sin (3051/2048) ∧ Real.sin (3051/2048) ≤ (2491793069/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-877819503/10000000000) ≤ Real.cos (3397/2048) ∧ Real.cos (3397/2048) ≤ (-438909751/5000000000)) ∧ ((622587321/625000000) ≤ Real.sin (3397/2048) ∧ Real.sin (3397/2048) ≤ (9961397137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-2284382413/10000000000) ≤ Real.cos (3689/2048) ∧ Real.cos (3689/2048) ≤ (-571095603/2500000000)) ∧ ((486779203/500000000) ≤ Real.sin (3689/2048) ∧ Real.sin (3689/2048) ≤ (9735584061/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((159582451/200000000) ≤ Real.cos (1325/2048) ∧ Real.cos (1325/2048) ≤ (7979122551/10000000000)) ∧ ((753467021/1250000000) ≤ Real.sin (1325/2048) ∧ Real.sin (1325/2048) ≤ (6027736169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((5183474727/10000000000) ≤ Real.cos (2101/2048) ∧ Real.cos (2101/2048) ≤ (647934341/1250000000)) ∧ ((1710340197/2000000000) ≤ Real.sin (2101/2048) ∧ Real.sin (2101/2048) ≤ (4275850493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((272858213/1000000000) ≤ Real.cos (2651/2048) ∧ Real.cos (2651/2048) ≤ (2728582131/10000000000)) ∧ ((9620542581/10000000000) ≤ Real.sin (2651/2048) ∧ Real.sin (2651/2048) ≤ (4810271291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((683017027/10000000000) ≤ Real.cos (3077/2048) ∧ Real.cos (3077/2048) ≤ (170754257/2500000000)) ∧ ((9976647119/10000000000) ≤ Real.sin (3077/2048) ∧ Real.sin (3077/2048) ≤ (124708089/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-40751269/400000000) ≤ Real.cos (1713/1024) ∧ Real.cos (1713/1024) ≤ (-254695431/2500000000)) ∧ ((9947968827/10000000000) ≤ Real.sin (1713/1024) ∧ Real.sin (1713/1024) ≤ (2486992207/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-19489727/80000000) ≤ Real.cos (3721/2048) ∧ Real.cos (3721/2048) ≤ (-1218107937/5000000000)) ∧ ((1939740727/2000000000) ≤ Real.sin (3721/2048) ∧ Real.sin (3721/2048) ≤ (2424675909/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((7993814909/10000000000) ≤ Real.cos (165/256) ∧ Real.cos (165/256) ≤ (799381491/1000000000)) ∧ ((751029743/1250000000) ≤ Real.sin (165/256) ∧ Real.sin (165/256) ≤ (1201647589/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((652625659/1250000000) ≤ Real.cos (523/512) ∧ Real.cos (523/512) ≤ (5221005273/10000000000)) ∧ ((4264419771/5000000000) ≤ Real.sin (523/512) ∧ Real.sin (523/512) ≤ (8528839543/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((8688173/31250000) ≤ Real.cos (165/128) ∧ Real.cos (165/128) ≤ (2780215361/10000000000)) ∧ ((9605748411/10000000000) ≤ Real.sin (165/128) ∧ Real.sin (165/128) ≤ (2401437103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((23322849/312500000) ≤ Real.cos (383/256) ∧ Real.cos (383/256) ≤ (746331169/10000000000)) ∧ ((4986055299/5000000000) ≤ Real.sin (383/256) ∧ Real.sin (383/256) ≤ (9972110599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-475377379/5000000000) ≤ Real.cos (853/512) ∧ Real.cos (853/512) ≤ (-950754757/10000000000)) ∧ ((2488675167/2500000000) ≤ Real.sin (853/512) ∧ Real.sin (853/512) ≤ (9954700669/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-295046397/1250000000) ≤ Real.cos (3705/2048) ∧ Real.cos (3705/2048) ≤ (-94414847/400000000)) ∧ ((9717440399/10000000000) ≤ Real.sin (3705/2048) ∧ Real.sin (3705/2048) ≤ (24293601/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (29/32) ≤ t) (h4 : t ≤ (117/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/32) ≤ t ∧ t ≤ (117/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (658651/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (664357/1048576) := imul_nn (658651/1048576) (664357/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (323/512) (2853/1048576) (by norm_num) hx2
  have hc2 : (4029565357/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (809125767/1000000000) := cos_encl2 _ (323/512) (isub (4029565357/5000000000) (809125767/1000000000) (imul_nn (4037589623/5000000000) (4037604569/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-4012133/2500000000) (4012133/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5876396261/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1184072137/2000000000) := sin_encl2 _ (323/512) (iadd (5876396261/10000000000) (1184072137/2000000000) (imul_nn (1474591889/2500000000) (589838939/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4394259/2000000000) (4394259/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5637279027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1430346129/2500000000) := imul_nn (5637279027/10000000000) (1430346129/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1027619683/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (167453127/400000000) := imul_nn (1027619683/2500000000) (167453127/400000000) hp2 hs2 (by norm_num)
  have hS2 : (15637279027/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3930346129/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1027619683/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (167453127/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (260995/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (263293/262144) := imul_nn (260995/262144) (263293/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1) (1149/262144) (by norm_num) hx3
  have hc3 : (5366088751/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2719952733/5000000000) := cos_encl2 _ (1) (isub (5366088751/10000000000) (2719952733/5000000000) (imul_nn (2701485579/5000000000) (5403023059/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-36882407/10000000000) (36882407/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8390947097/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (843839177/1000000000) := sin_encl2 _ (1) (iadd (8390947097/10000000000) (843839177/1000000000) (imul_nn (4207314509/5000000000) (8414709849/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-23681921/10000000000) (23681921/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3045384237/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1570365901/5000000000) := imul_nn (3045384237/10000000000) (1570365901/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4762063993/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2435954591/5000000000) := imul_nn (4762063993/10000000000) (2435954591/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (583833227/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9431058159/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (354901709/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9058237357/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (658651/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (664357/524288) := imul_nn (658651/524288) (664357/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (323/256) (2853/524288) (by norm_num) hx4
  have hc4 : (597983477/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3093638623/10000000000) := cos_encl2 _ (323/256) (isub (597983477/2000000000) (3093638623/10000000000) (imul_nn (608351097/2000000000) (3041800523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-518381/100000000) (518381/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9509452073/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9542698041/10000000000) := sin_encl2 _ (323/256) (iadd (9509452073/10000000000) (9542698041/10000000000) (imul_nn (1905200907/2000000000) (9526145579/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8276231/5000000000) (8276231/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1462924377/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1546819681/10000000000) := imul_nn (1462924377/10000000000) (1546819681/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (930568137/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4771350159/10000000000) := imul_nn (930568137/2000000000) (4771350159/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20145587641/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20408935999/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1352538341/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3457396879/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1529403/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1542597/1048576) := imul_nn (1529403/1048576) (1542597/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (375/256) (6597/1048576) (by norm_num) hx5
  have hc5 : (198992499/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (140013201/1250000000) := cos_encl2 _ (375/256) (isub (198992499/2000000000) (140013201/1250000000) (imul_nn (528761793/5000000000) (1057544517/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62561091/10000000000) (62561091/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4968536261/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2487644043/2500000000) := sin_encl2 _ (375/256) (iadd (4968536261/5000000000) (2487644043/2500000000) (imul_nn (9943725947/10000000000) (9943922747/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-266137/400000000) (266137/400000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (433910503/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (500926651/10000000000) := imul_nn (433910503/10000000000) (500926651/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (270851927/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2225017337/5000000000) := imul_nn (270851927/625000000) (2225017337/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (643109317/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (418197253/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8929507121/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1827962219/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (851329/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (858751/524288) := imul_nn (851329/524288) (858751/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (835/512) (3711/524288) (by norm_num) hx6
  have hc6 : (-167730871/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-264800151/5000000000) := cos_encl2 _ (835/512) (isub (-167730871/2500000000) (-264800151/5000000000) (imul_py (-150067353/2500000000) (-300127187/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-8831759/1250000000) (8831759/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1247183589/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (156034631/156250000) := sin_encl2 _ (835/512) (iadd (1247183589/1250000000) (156034631/156250000) (imul_nn (4990858761/5000000000) (4990983787/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-424881/1000000000) (424881/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-8559483/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-210239269/10000000000) := imul_px (-8559483/312500000) (-210239269/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3960828049/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2038428553/5000000000) := imul_nn (3960828049/10000000000) (2038428553/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (317274917/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20699623381/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21819842291/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (349319989/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10349811691/10000000000) (-9835522427/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4943558019/2500000000) (20435219357/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-25678449/156250000) (-630717807/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7780999649/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2334565329/2500000000) := iadd (7780999649/10000000000) (2334565329/2500000000) (iadd (1884884077/2000000000) (1059969693/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9200972593/5000000000) (18920749497/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-349319989/312500000) (-10568986109/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11882484147/5000000000) (6115285659/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4509788659/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6334020851/10000000000) := isub (4509788659/10000000000) (6334020851/10000000000) (isub (5794186259/2000000000) (6019797829/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7780999649/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4509788659/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (117/128) (856159/2097152) (7780999649/10000000000) (4509788659/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (117/128) ≤ t) (h4 : t ≤ (59/64)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (117/128) ≤ t ∧ t ≤ (59/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (664237/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (670035/1048576) := imul_nn (664237/1048576) (670035/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1303/2048) (2899/1048576) (by norm_num) hx2
  have hc2 : (4013477151/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4029919487/5000000000) := cos_encl2 _ (1303/2048) (isub (4013477151/5000000000) (4029919487/5000000000) (imul_nn (8043381267/10000000000) (8043412009/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-3285393/2000000000) (3285393/2000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5919416461/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1490978611/2500000000) := sin_encl2 _ (1303/2048) (iadd (5919416461/10000000000) (1490978611/2500000000) (imul_nn (2970827049/5000000000) (5941676807/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-22237637/10000000000) (22237637/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2807385979/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2849584069/5000000000) := imul_nn (2807385979/5000000000) (2849584069/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4140570919/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4217125341/10000000000) := imul_nn (4140570919/10000000000) (4217125341/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7807385979/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7849584069/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4140570919/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4217125341/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1052579/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1061981/1048576) := imul_nn (1052579/1048576) (1061981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2065/2048) (4701/1048576) (by norm_num) hx3
  have hc3 : (529501067/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2685456921/5000000000) := cos_encl2 _ (2065/2048) (isub (529501067/1000000000) (2685456921/5000000000) (imul_nn (2666467729/5000000000) (2666494527/5000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-9481197/2500000000) (9481197/2500000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1687054951/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8483177727/10000000000) := sin_encl2 _ (2065/2048) (iadd (1687054951/2000000000) (8483177727/10000000000) (imul_nn (4229591867/5000000000) (2114817187/2500000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-23908979/10000000000) (23908979/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3005045719/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1550449729/5000000000) := imul_nn (3005045719/10000000000) (1550449729/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1196805251/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2448883187/5000000000) := imul_nn (1196805251/2500000000) (2448883187/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18619817677/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4700016899/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8927791923/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1822978343/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (664237/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (670035/524288) := imul_nn (664237/524288) (670035/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1303/1024) (2899/524288) (by norm_num) hx4
  have hc4 : (2886398873/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1496073443/5000000000) := cos_encl2 _ (1303/1024) (isub (2886398873/10000000000) (1496073443/5000000000) (imul_nn (734812603/2500000000) (2939295347/10000000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-52851539/10000000000) (52851539/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2385468061/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4787261733/5000000000) := sin_encl2 _ (1303/1024) (iadd (2385468061/2500000000) (4787261733/5000000000) (imul_nn (1911624959/2000000000) (1911654183/2000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-16252551/10000000000) (16252551/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (141227423/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (7480369/50000000) := imul_nn (141227423/1000000000) (7480369/50000000) hp4 hc4 (by norm_num)
  have hi4 : (4668703417/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (38298103/80000000) := imul_nn (4668703417/10000000000) (38298103/80000000) hp4 hs4 (by norm_num)
  have hS4 : (20032091907/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5074035349/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (679824767/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1390215459/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (385647/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (389009/262144) := imul_nn (385647/262144) (389009/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1513/1024) (1681/262144) (by norm_num) hx5
  have hc5 : (433677957/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (497533949/5000000000) := cos_encl2 _ (1513/1024) (isub (433677957/5000000000) (497533949/5000000000) (imul_nn (232800583/2500000000) (23280537/250000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-31923209/5000000000) (31923209/5000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9950370747/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (622657399/625000000) := sin_encl2 _ (1513/1024) (iadd (9950370747/10000000000) (622657399/625000000) (imul_nn (9956342211/10000000000) (248913673/250000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-746433/1250000000) (746433/1250000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (378260329/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (222504033/5000000000) := imul_nn (378260329/10000000000) (222504033/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2169715143/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (891075079/2000000000) := imul_nn (2169715143/5000000000) (891075079/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5102588059/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10370574731/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8967962813/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3671505997/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (214667/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (216565/131072) := imul_nn (214667/131072) (216565/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3369/2048) (949/131072) (by norm_num) hx6
  have hc6 : (-813754339/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-669327683/10000000000) := cos_encl2 _ (3369/2048) (isub (-813754339/10000000000) (-669327683/10000000000) (imul_py (-74155073/1000000000) (-185382823/2500000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-72203609/10000000000) (72203609/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2491709197/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9977836271/10000000000) := sin_encl2 _ (3369/2048) (iadd (2491709197/2500000000) (9977836271/10000000000) (imul_nn (1994441167/2000000000) (1246558403/1250000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-5369047/10000000000) (5369047/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-332213927/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-13285393/500000000) := imul_px (-332213927/10000000000) (-13285393/500000000) hp6 hc6 (by norm_num)
  have hi6 : (3956607417/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2036717969/5000000000) := imul_nn (3956607417/10000000000) (2036717969/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (20078138309/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10237720801/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21892533043/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22430965923/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (932383/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (940513/524288) := imul_nn (932383/524288) (940513/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1829/1024) (4065/524288) (by norm_num) hx7
  have hc7 : (-442500919/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-515238569/2500000000) := cos_encl2 _ (1829/1024) (isub (-442500919/2000000000) (-515238569/2500000000) (imul_py (-2136761549/10000000000) (-1068348661/5000000000) pt20.1 hd7.1 (by norm_num)) (imul_px (-37871523/5000000000) (37871523/5000000000) pt20.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2438046191/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4892806307/5000000000) := sin_encl2 _ (1829/1024) (iadd (2438046191/2500000000) (4892806307/5000000000) (imul_nn (38159187/39062500) (4884522753/5000000000) pt20.2 hd7.1 (by norm_num)) (imul_nx (-4141777/2500000000) (4141777/2500000000) pt20.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-16724969/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-755639273/10000000000) := imul_px (-16724969/200000000) (-755639273/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3575593061/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3698615313/10000000000) := imul_nn (3575593061/10000000000) (3698615313/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (19241889859/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19719802329/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3183515763/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6532395309/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1971980233/2000000000) (-11650363/12500000) hM hS7 (by norm_num)
  have e2 := imul_nn (2909932377/1250000000) (12044103851/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-117074783/200000000) (-5289474911/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7565818701/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9478442391/10000000000) := iadd (7565818701/10000000000) (9478442391/10000000000) (iadd (13419557851/10000000000) (7383958651/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17588289949/10000000000) (18179192773/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6532395309/5000000000) (-12336123581/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (25029151427/10000000000) (25890307191/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4034106339/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1553707991/2500000000) := isub (4034106339/10000000000) (1553707991/2500000000) (isub (2992441353/1000000000) (31243983391/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7565818701/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4034106339/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (59/64) (3170597/8388608) (7565818701/10000000000) (4034106339/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (29/32) ≤ t) (h4 : t ≤ (59/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/32) ≤ t ∧ t ≤ (59/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (329339/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (335237/524288) := imul_nn (329339/524288) (335237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (649/1024) (2949/524288) (by norm_num) hx2
  have hc2 : (4012228291/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1011400511/1250000000) := cos_encl2 _ (649/1024) (isub (4012228291/5000000000) (1011400511/1250000000) (imul_nn (40288833/50000000) (805789407/1000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-16655009/5000000000) (16655009/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (587660439/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1491836423/2500000000) := sin_encl2 _ (649/1024) (iadd (587660439/1000000000) (1491836423/2500000000) (imul_nn (29609641/50000000) (2961010941/5000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4532381/1000000000) (4532381/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5552561181/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1131943287/2000000000) := imul_nn (5552561181/10000000000) (1131943287/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (813268913/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4174098703/10000000000) := imul_nn (813268913/2000000000) (4174098703/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15552561181/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3131943287/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (813268913/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4174098703/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (260995/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (265597/262144) := imul_nn (260995/262144) (265597/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2057/2048) (2301/262144) (by norm_num) hx3
  have hc3 : (5291716773/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2720030557/5000000000) := cos_encl2 _ (2057/2048) (isub (5291716773/10000000000) (2720030557/5000000000) (imul_nn (1073157117/2000000000) (2682996151/5000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-18517203/2500000000) (18517203/2500000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4195473283/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8485472907/10000000000) := sin_encl2 _ (2057/2048) (iadd (4195473283/5000000000) (8485472907/10000000000) (imul_nn (8438047199/10000000000) (4219186137/5000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-47100633/10000000000) (47100633/10000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2952064333/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (385920869/1250000000) := imul_nn (2952064333/10000000000) (385920869/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1170254151/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (481571219/1000000000) := imul_nn (1170254151/2500000000) (481571219/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (9252312757/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18747083387/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8747361169/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8989810893/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (658605/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (670035/524288) := imul_nn (658605/524288) (670035/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2595/2048) (5715/524288) (by norm_num) hx4
  have hc4 : (2886397081/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3094607389/10000000000) := cos_encl2 _ (2595/2048) (isub (2886397081/10000000000) (3094607389/10000000000) (imul_nn (1495206699/5000000000) (93455971/312500000) pt29.1 hd4.1 (by norm_num)) (imul_px (-104016317/10000000000) (104016317/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9509180041/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9574944819/10000000000) := sin_encl2 _ (2595/2048) (iadd (9509180041/10000000000) (9574944819/10000000000) (imul_nn (2385444743/2500000000) (298198309/312500000) pt29.2 hd4.1 (by norm_num)) (imul_px (-32598931/10000000000) (32598931/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1382011219/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (757074321/5000000000) := imul_nn (1382011219/10000000000) (757074321/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4553009561/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (585611027/1250000000) := imul_nn (4553009561/10000000000) (585611027/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (19886636733/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20261232029/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1330037073/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13674699109/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1529403/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1555909/1048576) := imul_nn (1529403/1048576) (1555909/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3013/2048) (13253/1048576) (by norm_num) hx5
  have hc5 : (434279799/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1120167039/10000000000) := cos_encl2 _ (3013/2048) (isub (434279799/5000000000) (1120167039/10000000000) (imul_nn (198864721/2000000000) (124300379/1250000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-125764007/10000000000) (125764007/10000000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4968536111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2490750901/2500000000) := sin_encl2 _ (3013/2048) (iadd (4968536111/5000000000) (2490750901/2500000000) (imul_nn (621852533/625000000) (4975217649/5000000000) pt32.2 hd5.1 (by norm_num)) (imul_px (-6284153/5000000000) (6284153/5000000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (369378519/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (244256733/5000000000) := imul_nn (369378519/10000000000) (244256733/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (845201879/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4344942539/10000000000) := imul_nn (845201879/2000000000) (4344942539/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5064003813/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4149949099/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (140211041/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1126227603/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (106405/65536) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (108251/65536) := imul_nn (106405/65536) (108251/65536) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1677/1024) (923/65536) (by norm_num) hx6
  have hc6 : (-404507271/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-527901079/10000000000) := cos_encl2 _ (1677/1024) (isub (-404507271/5000000000) (-527901079/10000000000) (imul_py (-668490961/10000000000) (-33421233/500000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-140523581/10000000000) (140523581/10000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (124590331/125000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9987045909/10000000000) := sin_encl2 _ (1677/1024) (iadd (124590331/125000000) (9987045909/10000000000) (imul_nn (1995328283/2000000000) (4988815487/5000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-1882987/2000000000) (1882987/2000000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-160580303/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-40755811/2000000000) := imul_px (-160580303/5000000000) (-40755811/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3847523861/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (991158239/2500000000) := imul_nn (3847523861/10000000000) (991158239/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (9967427323/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (513649161/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10686951993/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5496068651/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1990390499/2000000000) (-1868892623/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19370100487/10000000000) (20266753151/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-481740909/2500000000) (-122267433/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1872796089/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4849807853/5000000000) := iadd (1872796089/2500000000) (4849807853/5000000000) (iadd (1177268499/1250000000) (2730572509/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9032981011/5000000000) (4735203203/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2662158253/2500000000) (-10019017493/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11542571583/5000000000) (2973474717/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4297181779/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3252151329/5000000000) := isub (4297181779/10000000000) (3252151329/5000000000) (isub (5616995903/2000000000) (462335091/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1872796089/2500000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4297181779/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (59/64) (3330089/8388608) (1872796089/2500000000) (4297181779/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (59/64) ≤ t) (h4 : t ≤ (119/128)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (59/64) ≤ t ∧ t ≤ (119/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (334911/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (337857/524288) := imul_nn (334911/524288) (337857/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (657/1024) (1473/524288) (by norm_num) hx2
  have hc2 : (1598907359/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8028197261/10000000000) := cos_encl2 _ (657/1024) (isub (1598907359/2000000000) (8028197261/10000000000) (imul_nn (4005675609/5000000000) (4005691419/5000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-16814423/10000000000) (16814423/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1192452203/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6007300991/10000000000) := sin_encl2 _ (657/1024) (iadd (1192452203/2000000000) (6007300991/10000000000) (imul_nn (748096149/1250000000) (2992396407/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-22508177/10000000000) (22508177/10000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2796048123/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5676794063/10000000000) := imul_nn (2796048123/5000000000) (5676794063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1042635061/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4247804269/10000000000) := imul_nn (1042635061/2500000000) (4247804269/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7796048123/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15676794063/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1042635061/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4247804269/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (265495/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267753/262144) := imul_nn (265495/262144) (267753/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2083/2048) (1129/262144) (by norm_num) hx3
  have hc3 : (2610876721/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5295067771/10000000000) := cos_encl2 _ (2083/2048) (isub (2610876721/5000000000) (5295067771/10000000000) (imul_nn (2629193111/5000000000) (5258434991/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-1831639/500000000) (1831639/500000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8483087513/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1705692077/2000000000) := sin_encl2 _ (2083/2048) (iadd (8483087513/10000000000) (1705692077/2000000000) (imul_nn (4252867253/5000000000) (531613337/625000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-22646993/10000000000) (22646993/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2963470483/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (611421939/2000000000) := imul_nn (2963470483/10000000000) (611421939/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1203588973/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (76936099/156250000) := imul_nn (1203588973/2500000000) (76936099/156250000) hp3 hs3 (by norm_num)
  have hS3 : (18555566729/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9366951879/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1123112017/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1834342921/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1339645/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1351427/1048576) := imul_nn (1339645/1048576) (1351427/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (657/512) (5891/1048576) (by norm_num) hx4
  have hc4 : (556506533/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (36129057/125000000) := cos_encl2 _ (657/512) (isub (556506533/2000000000) (36129057/125000000) (imul_nn (283640623/1000000000) (567290199/2000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-10774713/2000000000) (10774713/2000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (19146413/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9605228741/10000000000) := sin_encl2 _ (657/512) (iadd (19146413/20000000) (9605228741/10000000000) (imul_nn (9589141953/10000000000) (1198661661/1250000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-15935453/10000000000) (15935453/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1361453961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11561301/80000000) := imul_nn (1361453961/10000000000) (11561301/80000000) hp4 hc4 (by norm_num)
  have hi4 : (2342017413/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1200653879/2500000000) := imul_nn (2342017413/5000000000) (1200653879/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1991702069/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20179066383/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6834465481/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13974330121/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (777633/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (784479/524288) := imul_nn (777633/524288) (784479/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3051/2048) (3423/524288) (by norm_num) hx5
  have hc5 : (186130941/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (174937891/2000000000) := cos_encl2 _ (3051/2048) (isub (186130941/2500000000) (174937891/2000000000) (imul_nn (809597981/10000000000) (404807619/5000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-65074217/10000000000) (65074217/10000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (38912789/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1246557267/1250000000) := sin_encl2 _ (3051/2048) (iadd (38912789/39062500) (1246557267/1250000000) (imul_nn (2491739961/2500000000) (2491793069/2500000000) pt41.2 hd5.1 (by norm_num)) (imul_px (-264293/500000000) (264293/500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (2029327/62500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (24448323/625000000) := imul_nn (2029327/62500000) (24448323/625000000) hp5 hc5 (by norm_num)
  have hi5 : (4344359711/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4459820589/10000000000) := imul_nn (4344359711/10000000000) (4459820589/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2024171301/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20570239551/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18013290673/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1843415071/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (865917/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (873347/524288) := imul_nn (865917/524288) (873347/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3397/2048) (3715/524288) (by norm_num) hx6
  have hc6 : (-948403973/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-403606497/5000000000) := cos_encl2 _ (3397/2048) (isub (-948403973/10000000000) (-403606497/5000000000) (imul_py (-877819503/10000000000) (-109724683/1250000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-7058447/1000000000) (7058447/1000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (311091469/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9967617191/10000000000) := sin_encl2 _ (3397/2048) (iadd (311091469/312500000) (9967617191/10000000000) (imul_nn (4980573531/5000000000) (9961397137/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-3110027/5000000000) (3110027/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-96796107/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-320445191/10000000000) := imul_px (-96796107/2500000000) (-320445191/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (790375901/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (813852803/2000000000) := imul_nn (790375901/2000000000) (813852803/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (9927264291/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (506244859/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10982585089/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (900136589/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (1880569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1896967/1048576) := imul_nn (1880569/1048576) (1896967/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3689/2048) (8199/1048576) (by norm_num) hx7
  have hc7 : (-73765833/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-441637667/2000000000) := cos_encl2 _ (3689/2048) (isub (-73765833/312500000) (-441637667/2000000000) (imul_py (-2284382413/10000000000) (-1142156289/5000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-76124243/10000000000) (76124243/10000000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9717424457/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9753446049/10000000000) := sin_encl2 _ (3689/2048) (iadd (9717424457/10000000000) (9753446049/10000000000) (imul_nn (1947057289/2000000000) (9735584061/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-4465497/2500000000) (4465497/2500000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-111523499/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-404810977/5000000000) := imul_px (-111523499/1250000000) (-404810977/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (890712089/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3686457489/10000000000) := imul_nn (890712089/2500000000) (3686457489/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1896234059/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9720086203/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12764009267/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13094936107/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9720086203/10000000000) (-9184883723/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (11766821043/5000000000) (3043549603/1250000000) hT hI7 (by norm_num)
  have e3 := icmul (-780664493/1250000000) (-2833676839/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7568239939/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9496159423/10000000000) := iadd (7568239939/10000000000) (9496159423/10000000000) (iadd (13813555883/10000000000) (15163513101/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17480907731/10000000000) (4518321321/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-13094936107/10000000000) (-12365133977/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (6234984623/2500000000) (25805202423/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (808167857/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6228282899/10000000000) := isub (808167857/2000000000) (6228282899/10000000000) (isub (7461510427/2500000000) (31168221391/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7568239939/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (808167857/2000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (119/128) (3170597/8388608) (7568239939/10000000000) (808167857/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (119/128) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (119/128) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (42213/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (42587/65536) := imul_nn (42213/65536) (42587/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1325/2048) (187/65536) (by norm_num) hx2
  have hc2 : (7961890563/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1599264411/2000000000) := cos_encl2 _ (1325/2048) (isub (7961890563/10000000000) (1599264411/2000000000) (imul_nn (7979090067/10000000000) (7979122551/10000000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-1074969/625000000) (1074969/625000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1501236013/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3025251873/5000000000) := sin_encl2 _ (1325/2048) (iadd (1501236013/2500000000) (3025251873/5000000000) (imul_nn (6027711629/10000000000) (6027736169/10000000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-22767577/10000000000) (22767577/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2784630271/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5654254883/10000000000) := imul_nn (2784630271/5000000000) (5654254883/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4200396589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2139176619/5000000000) := imul_nn (4200396589/10000000000) (2139176619/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7784630271/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15654254883/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4200396589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2139176619/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1070979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1080445/1048576) := imul_nn (1070979/1048576) (1080445/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2101/2048) (4733/1048576) (by norm_num) hx3
  have hc3 : (5144821763/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (652759361/1250000000) := cos_encl2 _ (2101/2048) (isub (5144821763/10000000000) (652759361/1250000000) (imul_nn (5183421923/10000000000) (647934341/1250000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-241251/62500000) (241251/62500000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (533013563/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8575097847/10000000000) := sin_encl2 _ (2101/2048) (iadd (533013563/625000000) (8575097847/10000000000) (imul_nn (8551613869/10000000000) (4275850493/5000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-23396861/10000000000) (23396861/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (729952477/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1507483611/5000000000) := imul_nn (729952477/2500000000) (1507483611/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1209991991/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (990167299/2000000000) := imul_nn (1209991991/2500000000) (990167299/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (369781409/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3733844421/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9040364553/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9229189733/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (675713/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (681599/524288) := imul_nn (675713/524288) (681599/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2651/2048) (2943/524288) (by norm_num) hx4
  have hc4 : (2674535889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2782585383/10000000000) := cos_encl2 _ (2651/2048) (isub (2674535889/10000000000) (2782585383/10000000000) (imul_nn (2728539141/10000000000) (2728582131/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-13500813/2500000000) (13500813/2500000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2401268647/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4817929503/5000000000) := sin_encl2 _ (2651/2048) (iadd (2401268647/2500000000) (4817929503/5000000000) (imul_nn (2405097753/2500000000) (4810271291/5000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-1914553/1250000000) (1914553/1250000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (654306331/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43477907/312500000) := imul_nn (654306331/5000000000) (43477907/312500000) hp4 hc4 (by norm_num)
  have hi4 : (587453429/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1204482663/2500000000) := imul_nn (587453429/1250000000) (1204482663/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2474710389/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20060515129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2747998397/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2809424077/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (784353/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (791071/524288) := imul_nn (784353/524288) (791071/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3077/2048) (3359/524288) (by norm_num) hx5
  have hc5 : (123816957/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (186733813/2500000000) := cos_encl2 _ (3077/2048) (isub (123816957/2000000000) (186733813/2500000000) (imul_nn (683003009/10000000000) (170754257/2500000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-3994889/625000000) (3994889/625000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (498603321/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9981023063/10000000000) := sin_encl2 _ (3077/2048) (iadd (498603321/500000000) (9981023063/10000000000) (imul_nn (9976442363/10000000000) (124708089/125000000) pt47.2 hd5.1 (by norm_num)) (imul_px (-4375943/10000000000) (4375943/10000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (134993727/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (33403973/1000000000) := imul_nn (134993727/5000000000) (33403973/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4348891929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4463650943/10000000000) := imul_nn (4348891929/10000000000) (4463650943/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (10033835283/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20394554859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9044441957/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (144615401/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1746693/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1761531/1048576) := imul_nn (1746693/1048576) (1761531/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1713/1024) (7419/1048576) (by norm_num) hx6
  have hc6 : (-544583343/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-474185631/5000000000) := cos_encl2 _ (1713/1024) (isub (-544583343/5000000000) (-474185631/5000000000) (imul_py (-40751269/400000000) (-1018756223/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-70384961/10000000000) (70384961/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (621281977/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (398207081/400000000) := sin_encl2 _ (1713/1024) (iadd (621281977/625000000) (398207081/400000000) (imul_nn (9947719829/10000000000) (2486992207/2500000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-7208197/10000000000) (7208197/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-55581323/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-376481811/10000000000) := imul_px (-55581323/1250000000) (-376481811/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3946156929/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4064185337/10000000000) := imul_nn (3946156929/10000000000) (4064185337/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9811509991/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2502259131/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22035040843/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4514991333/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (948483/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (956669/524288) := imul_nn (948483/524288) (956669/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3721/2048) (4093/524288) (by norm_num) hx7
  have hc7 : (-2511931501/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2360426009/10000000000) := cos_encl2 _ (3721/2048) (isub (-2511931501/10000000000) (-2360426009/10000000000) (imul_py (-19489727/80000000) (-487228327/2000000000) pt49.1 hd7.1 (by norm_num)) (imul_px (-37857813/5000000000) (37857813/5000000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (967938909/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9717722633/10000000000) := sin_encl2 _ (3721/2048) (iadd (967938909/1000000000) (9717722633/10000000000) (imul_nn (9698408087/10000000000) (2424675909/2500000000) pt49.2 hd7.1 (by norm_num)) (imul_nx (-19018997/10000000000) (19018997/10000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-37976849/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-865439187/10000000000) := imul_px (-37976849/400000000) (-865439187/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1774451433/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1836477651/5000000000) := imul_nn (1774451433/5000000000) (1836477651/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (18673598757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19152633861/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25583943709/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26247911967/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (2027139/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2044285/1048576) := imul_nn (2027139/1048576) (2044285/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (497/256) (8573/1048576) (by norm_num) hx8
  have hc8 : (-1849023883/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772755719/5000000000) := cos_encl2 _ (497/256) (isub (-1849023883/5000000000) (-1772755719/5000000000) (imul_py (-14147813/39062500) (-905429769/2500000000) pt50.1 hd8.1 (by norm_num)) (imul_px (-38103819/5000000000) (38103819/5000000000) pt50.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9291142991/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1168834721/1250000000) := sin_encl2 _ (497/256) (iadd (9291142991/10000000000) (1168834721/1250000000) (imul_nn (9320754613/10000000000) (4660533073/5000000000) pt50.2 hd8.1 (by norm_num)) (imul_nx (-14805811/5000000000) (14805811/5000000000) pt50.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-261491571/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1213452943/10000000000) := imul_px (-261491571/2000000000) (-1213452943/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (3179898021/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3305965167/10000000000) := imul_nn (3179898021/10000000000) (3305965167/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8683070451/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8969590459/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2876384173/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14776938567/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-8969590459/10000000000) (-8411724499/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (6685346027/2500000000) (13853379907/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-261491571/250000000) (-1213452943/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7312130809/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9587411771/10000000000) := iadd (7312130809/10000000000) (9587411771/10000000000) (iadd (17771793649/10000000000) (3859007063/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16145084119/10000000000) (16817982111/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14776938567/10000000000) (-13932485837/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (3179898021/1250000000) (3305965167/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (181492431/500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (615573651/1000000000) := isub (181492431/500000000) (615573651/1000000000) (isub (7519392489/2500000000) (15797460339/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7312130809/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (181492431/500000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (33/64) (15/16) (1482911/4194304) (7312130809/10000000000) (181492431/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (59/64) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (59/64) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (335017/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (340823/524288) := imul_nn (335017/524288) (340823/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (165/256) (2903/524288) (by norm_num) hx2
  have hc2 : (1592084911/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8027082723/10000000000) := cos_encl2 _ (165/256) (isub (1592084911/2000000000) (8027082723/10000000000) (imul_nn (499605773/625000000) (799381491/1000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-33267813/10000000000) (33267813/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5963883823/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6052499963/10000000000) := sin_encl2 _ (165/256) (iadd (5963883823/10000000000) (6052499963/10000000000) (imul_nn (6008145841/10000000000) (1201647589/2000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22131009/5000000000) (22131009/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5508253913/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5614864181/10000000000) := imul_nn (5508253913/10000000000) (5614864181/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4126737987/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (846732653/2000000000) := imul_nn (4126737987/10000000000) (846732653/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15508253913/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15614864181/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4126737987/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (846732653/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (265495/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (270057/262144) := imul_nn (265495/262144) (270057/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (523/512) (2281/262144) (by norm_num) hx3
  have hc3 : (5146595421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647608737/5000000000) := cos_encl2 _ (523/512) (isub (5146595421/10000000000) (2647608737/5000000000) (imul_nn (2610403811/5000000000) (5221005273/10000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-74212201/10000000000) (74212201/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (265096469/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2143567301/2500000000) := sin_encl2 _ (523/512) (iadd (265096469/312500000) (2143567301/2500000000) (imul_nn (8528516669/10000000000) (8528839543/10000000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-45429661/10000000000) (45429661/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2871106189/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (601032933/2000000000) := imul_nn (2871106189/10000000000) (601032933/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (946483709/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (608263281/1250000000) := imul_nn (946483709/2000000000) (608263281/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (9189680051/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9310014423/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2214789133/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9099769513/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (1340069/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1363291/1048576) := imul_nn (1340069/1048576) (1363291/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (165/128) (11611/1048576) (by norm_num) hx4
  have hc4 : (133683969/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1443290447/5000000000) := cos_encl2 _ (165/128) (isub (133683969/500000000) (1443290447/5000000000) (imul_nn (2780044913/10000000000) (2780215361/10000000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-106365533/10000000000) (106365533/10000000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4787186937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192730681/200000000) := sin_encl2 _ (165/128) (iadd (4787186937/5000000000) (192730681/200000000) (imul_nn (1200644939/1250000000) (2401437103/2500000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-15392819/5000000000) (15392819/5000000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1280161667/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (176545519/1250000000) := imul_nn (1280161667/10000000000) (176545519/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (916844893/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (36836117/78125000) := imul_nn (916844893/2000000000) (36836117/78125000) hp4 hs4 (by norm_num)
  have hS4 : (19659521769/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10016196499/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13443380997/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13814792489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (777697/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (791071/524288) := imul_nn (777697/524288) (791071/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (383/256) (6687/524288) (by norm_num) hx5
  have hc5 : (619081773/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (873519859/10000000000) := cos_encl2 _ (383/256) (isub (619081773/10000000000) (873519859/10000000000) (imul_nn (746270463/10000000000) (746331169/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-12718869/1000000000) (12718869/1000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (199235609/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495407409/2500000000) := sin_encl2 _ (383/256) (iadd (199235609/200000000) (2495407409/2500000000) (imul_nn (9971299487/10000000000) (9972110599/10000000000) pt56.2 hd5.1 (by norm_num)) (imul_px (-9519037/10000000000) (9519037/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (263281309/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (380948733/10000000000) := imul_nn (263281309/10000000000) (380948733/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4236517239/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2176532747/5000000000) := imul_nn (4236517239/10000000000) (2176532747/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9961401539/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20413341731/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4419974559/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18167857983/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (1732015/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1761873/1048576) := imul_nn (1732015/1048576) (1761873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (853/512) (14929/1048576) (by norm_num) hx6
  have hc6 : (-273120963/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-404464651/5000000000) := cos_encl2 _ (853/512) (isub (-273120963/2500000000) (-404464651/5000000000) (imul_py (-475377379/5000000000) (-237664599/2500000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-70864547/5000000000) (70864547/5000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (497007773/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9968236949/10000000000) := sin_encl2 _ (853/512) (iadd (497007773/500000000) (9968236949/10000000000) (imul_nn (497684587/500000000) (9954700669/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_nx (-338407/250000000) (338407/250000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-433691557/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-312260867/10000000000) := imul_px (-433691557/10000000000) (-312260867/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3837073973/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3957166221/10000000000) := imul_nn (3837073973/10000000000) (3957166221/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (19489111521/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (628158777/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21516972209/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5531256051/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (470253/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (478227/262144) := imul_nn (470253/262144) (478227/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3705/2048) (3987/262144) (by norm_num) hx7
  have hc7 : (-627041413/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1106151849/5000000000) := cos_encl2 _ (3705/2048) (isub (-627041413/2500000000) (-1106151849/5000000000) (imul_py (-295046397/1250000000) (-1180049087/5000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-36948619/2500000000) (36948619/2500000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1210052141/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9753339753/10000000000) := sin_encl2 _ (3705/2048) (iadd (1210052141/1250000000) (9753339753/10000000000) (imul_nn (9716316481/10000000000) (24293601/25000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-35899353/10000000000) (35899353/10000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-919607987/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-24588737/312500000) := imul_px (-919607987/10000000000) (-24588737/312500000) hp7 hc7 (by norm_num)
  have hi7 : (3442988137/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (44700243/125000000) := imul_nn (3442988137/10000000000) (44700243/125000000) hp7 hs7 (by norm_num)
  have hS7 : (9284751767/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15089251/7812500) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12479980173/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6425260911/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-467766781/500000000) (-8704454781/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (23009963443/10000000000) (24094728417/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-6437255909/10000000000) (-172121159/312500000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3608685957/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (2470599137/2500000000) := iadd (3608685957/5000000000) (2470599137/2500000000) (iadd (13654627823/10000000000) (3847568409/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1711876107/1000000000) (45267753/25000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1556117877/1250000000) (-2924995353/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (24100916959/10000000000) (312901701/125000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1893303201/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6455127257/10000000000) := isub (1893303201/5000000000) (6455127257/10000000000) (isub (14409371241/5000000000) (3819505527/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3608685957/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1893303201/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (15/16) (6151293/16777216) (3608685957/5000000000) (1893303201/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (29/32) ≤ t) (h4 : t ≤ (59/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/32) ≤ t ∧ t ≤ (59/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp61 rp62 h1 h2
  have hx2 : (329339/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (335237/524288) := imul_nn (329339/524288) (335237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (649/1024) (2949/524288) (by norm_num) hx2
  have hc2 : (4012228291/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1011400511/1250000000) := cos_encl2 _ (649/1024) (isub (4012228291/5000000000) (1011400511/1250000000) (imul_nn (40288833/50000000) (805789407/1000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-16655009/5000000000) (16655009/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (587660439/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1491836423/2500000000) := sin_encl2 _ (649/1024) (iadd (587660439/1000000000) (1491836423/2500000000) (imul_nn (29609641/50000000) (2961010941/5000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4532381/1000000000) (4532381/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5492748971/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (111974997/200000000) := imul_nn (5492748971/10000000000) (111974997/200000000) hp2 hc2 (by norm_num)
  have hi2 : (2011270943/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4129135223/10000000000) := imul_nn (2011270943/5000000000) (4129135223/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15492748971/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (311974997/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2011270943/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4129135223/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3 : (260995/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (265597/262144) := imul_nn (260995/262144) (265597/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2057/2048) (2301/262144) (by norm_num) hx3
  have hc3 : (5291716773/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2720030557/5000000000) := cos_encl2 _ (2057/2048) (isub (5291716773/10000000000) (2720030557/5000000000) (imul_nn (1073157117/2000000000) (2682996151/5000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-18517203/2500000000) (18517203/2500000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4195473283/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8485472907/10000000000) := sin_encl2 _ (2057/2048) (iadd (4195473283/5000000000) (8485472907/10000000000) (imul_nn (8438047199/10000000000) (4219186137/5000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-47100633/10000000000) (47100633/10000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (580364443/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (758705523/2500000000) := imul_nn (580364443/2000000000) (758705523/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (46013489/100000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (946750417/2000000000) := imul_nn (46013489/100000000) (946750417/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (9197285593/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9316785971/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4311945393/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2215721827/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4 : (658605/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (670035/524288) := imul_nn (658605/524288) (670035/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2595/2048) (5715/524288) (by norm_num) hx4
  have hc4 : (2886397081/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3094607389/10000000000) := cos_encl2 _ (2595/2048) (isub (2886397081/10000000000) (3094607389/10000000000) (imul_nn (1495206699/5000000000) (93455971/312500000) pt29.1 hd4.1 (by norm_num)) (imul_px (-104016317/10000000000) (104016317/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9509180041/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9574944819/10000000000) := sin_encl2 _ (2595/2048) (iadd (9509180041/10000000000) (9574944819/10000000000) (imul_nn (2385444743/2500000000) (298198309/312500000) pt29.2 hd4.1 (by norm_num)) (imul_px (-32598931/10000000000) (32598931/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (676198757/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (370425887/2500000000) := imul_nn (676198757/5000000000) (370425887/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (178217911/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4584500689/10000000000) := imul_nn (178217911/400000000) (4584500689/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (197469687/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2011527549/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13079338561/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13447387997/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5 : (1529403/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1555909/1048576) := imul_nn (1529403/1048576) (1555909/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3013/2048) (13253/1048576) (by norm_num) hx5
  have hc5 : (434279799/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1120167039/10000000000) := cos_encl2 _ (3013/2048) (isub (434279799/5000000000) (1120167039/10000000000) (imul_nn (198864721/2000000000) (124300379/1250000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-125764007/10000000000) (125764007/10000000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4968536111/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2490750901/2500000000) := sin_encl2 _ (3013/2048) (iadd (4968536111/5000000000) (2490750901/2500000000) (imul_nn (621852533/625000000) (4975217649/5000000000) pt32.2 hd5.1 (by norm_num)) (imul_px (-6284153/5000000000) (6284153/5000000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (360205411/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (23819087/500000000) := imul_nn (360205411/10000000000) (23819087/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4121061119/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1059260097/2500000000) := imul_nn (4121061119/10000000000) (1059260097/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (20107174111/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2059165723/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (53751249/31250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3536885677/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9652339327/10000000000) (-9111063269/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1558786221/1000000000) (8151416209/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (360205411/2000000000) (23819087/100000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3868274969/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9573677849/10000000000) := iadd (3868274969/5000000000) (9573677849/10000000000) (iadd (5935522883/10000000000) (7191769149/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9111063269/5000000000) (18982934009/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4144787903/5000000000) (-1558786221/2000000000) hM hI5 (by norm_num)
  have f3 := icmul (4121061119/2000000000) (1059260097/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4830855703/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (333360211/500000000) := isub (4830855703/10000000000) (333360211/500000000) (isub (26016057643/10000000000) (5454501963/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3868274969/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4830855703/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (35/64) (59/64) (7134971/16777216) (3868274969/5000000000) (4830855703/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (29/32) ≤ t) (h4 : t ≤ (59/64)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/32) ≤ t ∧ t ≤ (59/64) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2 : (329339/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (335237/524288) := imul_nn (329339/524288) (335237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (649/1024) (2949/524288) (by norm_num) hx2
  have hc2 : (4012228291/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1011400511/1250000000) := cos_encl2 _ (649/1024) (isub (4012228291/5000000000) (1011400511/1250000000) (imul_nn (40288833/50000000) (805789407/1000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-16655009/5000000000) (16655009/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (587660439/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1491836423/2500000000) := sin_encl2 _ (649/1024) (iadd (587660439/1000000000) (1491836423/2500000000) (imul_nn (29609641/50000000) (2961010941/5000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4532381/1000000000) (4532381/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (169799407/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5538440121/10000000000) := imul_nn (169799407/312500000) (5538440121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (159168441/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2042328091/5000000000) := imul_nn (159168441/400000000) (2042328091/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (482299407/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15538440121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (159168441/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2042328091/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3 : (260995/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (265597/262144) := imul_nn (260995/262144) (265597/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2057/2048) (2301/262144) (by norm_num) hx3
  have hc3 : (5291716773/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2720030557/5000000000) := cos_encl2 _ (2057/2048) (isub (5291716773/10000000000) (2720030557/5000000000) (imul_nn (1073157117/2000000000) (2682996151/5000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-18517203/2500000000) (18517203/2500000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4195473283/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8485472907/10000000000) := sin_encl2 _ (2057/2048) (iadd (4195473283/5000000000) (8485472907/10000000000) (imul_nn (8438047199/10000000000) (4219186137/5000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-47100633/10000000000) (47100633/10000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2852435177/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1491585761/5000000000) := imul_nn (2852435177/10000000000) (1491585761/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (180921483/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2326593451/5000000000) := imul_nn (180921483/400000000) (2326593451/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18286016201/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18521611643/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (85022481/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2184460771/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4 : (658605/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (670035/524288) := imul_nn (658605/524288) (670035/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2595/2048) (5715/524288) (by norm_num) hx4
  have hc4 : (2886397081/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3094607389/10000000000) := cos_encl2 _ (2595/2048) (isub (2886397081/10000000000) (3094607389/10000000000) (imul_nn (1495206699/5000000000) (93455971/312500000) pt29.1 hd4.1 (by norm_num)) (imul_px (-104016317/10000000000) (104016317/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9509180041/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9574944819/10000000000) := sin_encl2 _ (2595/2048) (iadd (9509180041/10000000000) (9574944819/10000000000) (imul_nn (2385444743/2500000000) (298198309/312500000) pt29.2 hd4.1 (by norm_num)) (imul_px (-32598931/10000000000) (32598931/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (661709237/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (724976829/5000000000) := imul_nn (661709237/5000000000) (724976829/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2179988441/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4486264173/10000000000) := imul_nn (2179988441/5000000000) (4486264173/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (784377387/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19971565301/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6431112491/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13224107257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1131201941/1250000000) (-857912767/1000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (11656391389/10000000000) (6095486939/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (661709237/1250000000) (724976829/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7900449757/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (235291521/250000000) := iadd (7900449757/10000000000) (235291521/250000000) (iadd (2606775861/10000000000) (56435097/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8885525087/5000000000) (9205643381/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5992173601/10000000000) (-5627223429/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (2179988441/1250000000) (4486264173/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (5453216911/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1392710567/2000000000) := isub (5453216911/10000000000) (1392710567/2000000000) (isub (23398273603/10000000000) (24403460363/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7900449757/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5453216911/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (35/64) (9/16) (59/64) (7860831/16777216) (7900449757/10000000000) (5453216911/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (59/64) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (59/64) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp61 rp62 h1 h2
  have hx2 : (335017/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (340823/524288) := imul_nn (335017/524288) (340823/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (165/256) (2903/524288) (by norm_num) hx2
  have hc2 : (1592084911/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8027082723/10000000000) := cos_encl2 _ (165/256) (isub (1592084911/2000000000) (8027082723/10000000000) (imul_nn (499605773/625000000) (799381491/1000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-33267813/10000000000) (33267813/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5963883823/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6052499963/10000000000) := sin_encl2 _ (165/256) (iadd (5963883823/10000000000) (6052499963/10000000000) (imul_nn (6008145841/10000000000) (1201647589/2000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22131009/5000000000) (22131009/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5448918981/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1110876149/2000000000) := imul_nn (5448918981/10000000000) (1110876149/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (16329139/40000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (837611631/2000000000) := imul_nn (16329139/40000000) (837611631/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15448918981/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3110876149/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (16329139/40000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (837611631/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3 : (265495/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (270057/262144) := imul_nn (265495/262144) (270057/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (523/512) (2281/262144) (by norm_num) hx3
  have hc3 : (5146595421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647608737/5000000000) := cos_encl2 _ (523/512) (isub (5146595421/10000000000) (2647608737/5000000000) (imul_nn (2610403811/5000000000) (5221005273/10000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-74212201/10000000000) (74212201/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (265096469/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2143567301/2500000000) := sin_encl2 _ (523/512) (iadd (265096469/312500000) (2143567301/2500000000) (imul_nn (8528516669/10000000000) (8528839543/10000000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-45429661/10000000000) (45429661/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (705560481/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2954018831/10000000000) := imul_nn (705560481/2500000000) (2954018831/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (930375203/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (478328847/1000000000) := imul_nn (930375203/2000000000) (478328847/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (3654232181/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2313549947/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1746832153/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (71770773/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4 : (1340069/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1363291/1048576) := imul_nn (1340069/1048576) (1363291/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (165/128) (11611/1048576) (by norm_num) hx4
  have hc4 : (133683969/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1443290447/5000000000) := cos_encl2 _ (165/128) (isub (133683969/500000000) (1443290447/5000000000) (imul_nn (2780044913/10000000000) (2780215361/10000000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-106365533/10000000000) (106365533/10000000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4787186937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192730681/200000000) := sin_encl2 _ (165/128) (iadd (4787186937/5000000000) (192730681/200000000) (imul_nn (1200644939/1250000000) (2401437103/2500000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-15392819/5000000000) (15392819/5000000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (156591299/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1382100091/10000000000) := imul_nn (156591299/1250000000) (1382100091/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4485993807/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4613989723/10000000000) := imul_nn (4485993807/10000000000) (4613989723/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19523891297/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19890499667/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3305038643/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3396334087/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5 : (777697/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (791071/524288) := imul_nn (777697/524288) (791071/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (383/256) (6687/524288) (by norm_num) hx5
  have hc5 : (619081773/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (873519859/10000000000) := cos_encl2 _ (383/256) (isub (619081773/10000000000) (873519859/10000000000) (imul_nn (746270463/10000000000) (746331169/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-12718869/1000000000) (12718869/1000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (199235609/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495407409/2500000000) := sin_encl2 _ (383/256) (iadd (199235609/200000000) (2495407409/2500000000) (imul_nn (9971299487/10000000000) (9972110599/10000000000) pt56.2 hd5.1 (by norm_num)) (imul_px (-9519037/10000000000) (9519037/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (256743009/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (74297653/2000000000) := imul_nn (256743009/10000000000) (74297653/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1032827003/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4244961619/10000000000) := imul_nn (1032827003/2500000000) (4244961619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9890317153/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5065496983/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2168932823/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17830297967/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2374451711/2500000000) (-8963099919/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (15995879569/10000000000) (3343180869/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (256743009/2000000000) (74297653/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (778178777/1000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9610245751/10000000000) := iadd (778178777/1000000000) (9610245751/10000000000) (iadd (259922909/400000000) (3876402213/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (72941089/40000000) (18995613687/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8357952173/10000000000) (-7862381483/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1032827003/500000000) (4244961619/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2436422819/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (33485129/50000000) := isub (2436422819/5000000000) (33485129/50000000) (isub (26097653733/10000000000) (1367678293/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (778178777/1000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2436422819/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (35/64) (15/16) (7134971/16777216) (778178777/1000000000) (2436422819/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (59/64) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (59/64) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2 : (335017/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (340823/524288) := imul_nn (335017/524288) (340823/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (165/256) (2903/524288) (by norm_num) hx2
  have hc2 : (1592084911/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8027082723/10000000000) := cos_encl2 _ (165/256) (isub (1592084911/2000000000) (8027082723/10000000000) (imul_nn (499605773/625000000) (799381491/1000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-33267813/10000000000) (33267813/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5963883823/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6052499963/10000000000) := sin_encl2 _ (165/256) (iadd (5963883823/10000000000) (6052499963/10000000000) (imul_nn (6008145841/10000000000) (1201647589/2000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22131009/5000000000) (22131009/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5390223171/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (34340931/62500000) := imul_nn (5390223171/10000000000) (34340931/62500000) hp2 hc2 (by norm_num)
  have hi2 : (2019155169/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1035736099/2500000000) := imul_nn (2019155169/5000000000) (1035736099/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15390223171/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (96840931/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2019155169/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1035736099/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3 : (265495/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (270057/262144) := imul_nn (265495/262144) (270057/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (523/512) (2281/262144) (by norm_num) hx3
  have hc3 : (5146595421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647608737/5000000000) := cos_encl2 _ (523/512) (isub (5146595421/10000000000) (2647608737/5000000000) (imul_nn (2610403811/5000000000) (5221005273/10000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-74212201/10000000000) (74212201/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (265096469/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2143567301/2500000000) := sin_encl2 _ (523/512) (iadd (265096469/312500000) (2143567301/2500000000) (imul_nn (8528516669/10000000000) (8528839543/10000000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-45429661/10000000000) (45429661/10000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (346776161/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (725935869/2500000000) := imul_nn (346776161/1250000000) (725935869/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4572704253/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4701880213/10000000000) := imul_nn (4572704253/10000000000) (4701880213/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18164432459/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4599573109/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8611014591/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8844824609/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4 : (1340069/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1363291/1048576) := imul_nn (1340069/1048576) (1363291/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (165/128) (11611/1048576) (by norm_num) hx4
  have hc4 : (133683969/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1443290447/5000000000) := cos_encl2 _ (165/128) (isub (133683969/500000000) (1443290447/5000000000) (imul_nn (2780044913/10000000000) (2780215361/10000000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-106365533/10000000000) (106365533/10000000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4787186937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192730681/200000000) := sin_encl2 _ (165/128) (iadd (4787186937/5000000000) (192730681/200000000) (imul_nn (1200644939/1250000000) (2401437103/2500000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-15392819/5000000000) (15392819/5000000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1225887009/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1352484499/10000000000) := imul_nn (1225887009/10000000000) (1352484499/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4389868377/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4515121317/10000000000) := imul_nn (4389868377/10000000000) (4515121317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4847579867/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3950155387/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1625110371/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6679972963/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5 : (777697/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (791071/524288) := imul_nn (777697/524288) (791071/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (383/256) (6687/524288) (by norm_num) hx5
  have hc5 : (619081773/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (873519859/10000000000) := cos_encl2 _ (383/256) (isub (619081773/10000000000) (873519859/10000000000) (imul_nn (746270463/10000000000) (746331169/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-12718869/1000000000) (12718869/1000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (199235609/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495407409/2500000000) := sin_encl2 _ (383/256) (iadd (199235609/200000000) (2495407409/2500000000) (imul_nn (9971299487/10000000000) (9972110599/10000000000) pt56.2 hd5.1 (by norm_num)) (imul_px (-9519037/10000000000) (9519037/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (250367069/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (362262771/10000000000) := imul_nn (250367069/10000000000) (362262771/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4028711367/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (103488569/250000000) := imul_nn (4028711367/10000000000) (103488569/250000000) hp5 hs5 (by norm_num)
  have hS5 : (19640686537/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10056519853/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3405918867/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8749744343/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9113721117/10000000000) (-8592800359/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (15699157277/10000000000) (4101442661/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (250367069/2000000000) (362262771/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1567454301/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (481214207/500000000) := iadd (1567454301/2000000000) (481214207/500000000) (iadd (1286218/1953125) (1562594057/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18106257901/10000000000) (754238989/400000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7929455811/10000000000) (-7450447521/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (4028711367/2000000000) (103488569/50000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2429495811/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6641873701/10000000000) := isub (2429495811/5000000000) (6641873701/10000000000) (isub (12778352711/5000000000) (3348178817/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1567454301/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2429495811/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (15/16) (3478891/8388608) (1567454301/2000000000) (2429495811/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (29/32) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (59/64) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        rcases le_total t (117/128) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g5 | g5
      · 
        rcases le_total t (119/128) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (59/64) with g7 | g7
    · 
      rcases le_total σ (35/64) with g8 | g8
      · 
        exact bx6 σ t g1 g8 h3 g7
      · 
        exact bx7 σ t g8 h2 h3 g7
    · 
      rcases le_total σ (35/64) with g9 | g9
      · 
        exact bx8 σ t g1 g9 g7 h4
      · 
        exact bx9 σ t g9 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (29/32) ≤ |s.im| → |s.im| ≤ (15/16) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c18
end EM

#print axioms EM.RB_T100_c18.zeta_ne_zero_rect
