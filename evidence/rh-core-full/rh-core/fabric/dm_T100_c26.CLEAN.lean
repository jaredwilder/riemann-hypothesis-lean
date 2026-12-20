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

namespace RB_T100_c26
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

theorem pt0 : ((8155093969/10000000000) ≤ Real.cos (79/128) ∧ Real.cos (79/128) ≤ (815509397/1000000000)) ∧ ((5787438323/10000000000) ≤ Real.sin (79/128) ∧ Real.sin (79/128) ≤ (1446859581/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5582547021/10000000000) ≤ Real.cos (501/512) ∧ Real.cos (501/512) ≤ (2791273511/5000000000)) ∧ ((1659339251/2000000000) ≤ Real.sin (501/512) ∧ Real.sin (501/512) ≤ (129635879/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((824125511/2500000000) ≤ Real.cos (2529/2048) ∧ Real.cos (2529/2048) ≤ (659300409/2000000000)) ∧ ((9441031419/10000000000) ≤ Real.sin (2529/2048) ∧ Real.sin (2529/2048) ≤ (472051571/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4012985129/5000000000) ≤ Real.cos (1309/2048) ∧ Real.cos (1309/2048) ≤ (8025970259/10000000000)) ∧ ((5965215957/10000000000) ≤ Real.sin (1309/2048) ∧ Real.sin (1309/2048) ≤ (2982607979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((5295763157/10000000000) ≤ Real.cos (1037/1024) ∧ Real.cos (1037/1024) ≤ (2647881579/5000000000)) ∧ ((8482622977/10000000000) ≤ Real.sin (1037/1024) ∧ Real.sin (1037/1024) ≤ (4241311489/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((1443957413/5000000000) ≤ Real.cos (2617/2048) ∧ Real.cos (2617/2048) ≤ (2887914827/10000000000)) ∧ ((9573920197/10000000000) ≤ Real.sin (2617/2048) ∧ Real.sin (2617/2048) ≤ (4786960099/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((1618490979/2000000000) ≤ Real.cos (643/1024) ∧ Real.cos (643/1024) ≤ (505778431/625000000)) ∧ ((587470627/1000000000) ≤ Real.sin (643/1024) ∧ Real.sin (643/1024) ≤ (5874706271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((5439949473/10000000000) ≤ Real.cos (2039/2048) ∧ Real.cos (2039/2048) ≤ (2719974737/5000000000)) ∧ ((4195442459/5000000000) ≤ Real.sin (2039/2048) ∧ Real.sin (2039/2048) ≤ (8390884919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((493498059/625000000) ≤ Real.cos (1353/2048) ∧ Real.cos (1353/2048) ≤ (1579193789/2000000000)) ∧ ((383516187/625000000) ≤ Real.sin (1353/2048) ∧ Real.sin (1353/2048) ≤ (6136258993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((1000558623/2000000000) ≤ Real.cos (67/64) ∧ Real.cos (67/64) ≤ (1250698279/2500000000)) ∧ ((8658640831/10000000000) ≤ Real.sin (67/64) ∧ Real.sin (67/64) ≤ (135291263/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((1234632557/5000000000) ≤ Real.cos (1353/1024) ∧ Real.cos (1353/1024) ≤ (493853023/2000000000)) ∧ ((1211292761/1250000000) ≤ Real.sin (1353/1024) ∧ Real.sin (1353/1024) ≤ (9690342089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((366084573/10000000000) ≤ Real.cos (1571/1024) ∧ Real.cos (1571/1024) ≤ (183042287/5000000000)) ∧ ((9993296857/10000000000) ≤ Real.sin (1571/1024) ∧ Real.sin (1571/1024) ≤ (4996648429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3881161581/5000000000) ≤ Real.cos (1397/2048) ∧ Real.cos (1397/2048) ≤ (7762323163/10000000000)) ∧ ((1576117443/2500000000) ≤ Real.sin (1397/2048) ∧ Real.sin (1397/2048) ≤ (6304469773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((4699669703/10000000000) ≤ Real.cos (2215/2048) ∧ Real.cos (2215/2048) ≤ (587458713/1250000000)) ∧ ((551677501/625000000) ≤ Real.sin (2215/2048) ∧ Real.sin (2215/2048) ≤ (8826840017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((15984007/78125000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045952897/10000000000)) ∧ ((2447116629/2500000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (9788466517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-17094879/1250000000) ≤ Real.cos (3245/2048) ∧ Real.cos (3245/2048) ≤ (-136759031/10000000000)) ∧ ((2499766201/2500000000) ≤ Real.sin (3245/2048) ∧ Real.sin (3245/2048) ≤ (1999812961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((1957399449/2500000000) ≤ Real.cos (1375/2048) ∧ Real.cos (1375/2048) ≤ (7829597797/10000000000)) ∧ ((3110361649/5000000000) ≤ Real.sin (1375/2048) ∧ Real.sin (1375/2048) ≤ (6220723299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((2424912697/5000000000) ≤ Real.cos (545/512) ∧ Real.cos (545/512) ≤ (969965079/2000000000)) ∧ ((8745238341/10000000000) ≤ Real.sin (545/512) ∧ Real.sin (545/512) ≤ (4372619171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((2260520329/10000000000) ≤ Real.cos (1375/1024) ∧ Real.cos (1375/1024) ≤ (226052033/1000000000)) ∧ ((2435288071/2500000000) ≤ Real.sin (1375/1024) ∧ Real.sin (1375/1024) ≤ (1948230457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7/8) ≤ t) (h4 : t ≤ (29/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/8) ≤ t ∧ t ≤ (29/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (635657/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (658679/1048576) := imul_nn (635657/1048576) (658679/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (79/128) (11511/1048576) (by norm_num) hx2
  have hc2 : (8091069557/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8218626993/10000000000) := cos_encl2 _ (79/128) (isub (8091069557/10000000000) (8218626993/10000000000) (imul_nn (407730129/500000000) (815509397/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-63533023/10000000000) (63533023/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1139513011/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5876962867/10000000000) := sin_encl2 _ (79/128) (iadd (1139513011/2000000000) (5876962867/10000000000) (imul_nn (2893544799/5000000000) (1446859581/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-89524543/10000000000) (89524543/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2511988911/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (532912143/1000000000) := imul_nn (2511988911/5000000000) (532912143/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (3537782029/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3810739773/10000000000) := imul_nn (3537782029/10000000000) (3810739773/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7511988911/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1532912143/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3537782029/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3810739773/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1007981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1044115/1048576) := imul_nn (1007981/1048576) (1044115/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (501/512) (18067/1048576) (by norm_num) hx3
  have hc3 : (2719383003/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (286274969/500000000) := cos_encl2 _ (501/512) (isub (2719383003/5000000000) (286274969/500000000) (imul_nn (1395429591/2500000000) (2791273511/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-71476179/5000000000) (71476179/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8199277243/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8392883731/10000000000) := sin_encl2 _ (501/512) (iadd (8199277243/10000000000) (8392883731/10000000000) (imul_nn (4147732359/5000000000) (129635879/156250000) pt3.2 hd3.1 (by norm_num)) (imul_px (-3847499/400000000) (3847499/400000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2555520607/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1440730321/5000000000) := imul_nn (2555520607/10000000000) (1440730321/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3852605891/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4223869839/10000000000) := imul_nn (3852605891/10000000000) (4223869839/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17579498429/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2276322759/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (92379849/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2008652403/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (635965/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (658883/524288) := imul_nn (635965/524288) (658883/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2529/2048) (11459/524288) (by norm_num) hx4
  have hc4 : (1544684293/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (437856017/1250000000) := cos_encl2 _ (2529/2048) (isub (1544684293/5000000000) (437856017/1250000000) (imul_nn (3295714677/10000000000) (659300409/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-206346091/10000000000) (206346091/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9366727073/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (594567549/625000000) := sin_encl2 _ (2529/2048) (iadd (9366727073/10000000000) (594567549/625000000) (imul_nn (9438776437/10000000000) (472051571/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-18012341/2500000000) (18012341/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (297778511/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (294553353/2000000000) := imul_nn (297778511/2500000000) (294553353/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3611365837/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1999879621/5000000000) := imul_nn (3611365837/10000000000) (1999879621/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18770612473/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19683348837/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11001753757/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6017184427/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3690627907/5000000000) (-5865816397/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (9626534537/10000000000) (5453073387/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (297778511/625000000) (294553353/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7009734899/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10931397437/10000000000) := iadd (7009734899/10000000000) (10931397437/10000000000) (iadd (2245278723/10000000000) (5040330377/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16424285913/10000000000) (4459508721/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4512888321/10000000000) (-3438048049/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3611365837/2500000000) (1999879621/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1931648497/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (7905459857/10000000000) := isub (1931648497/5000000000) (7905459857/10000000000) (isub (9931166981/5000000000) (4470184641/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7009734899/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1931648497/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (5/8) (11/16) (29/32) (7053953/16777216) (7009734899/10000000000) (1931648497/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (29/32) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/32) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (329339/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (340869/524288) := imul_nn (329339/524288) (340869/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1309/2048) (5765/524288) (by norm_num) hx2
  have hc2 : (3979946171/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1011445371/1250000000) := cos_encl2 _ (1309/2048) (isub (3979946171/5000000000) (1011445371/1250000000) (imul_nn (8025485051/10000000000) (8025970259/10000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-65592709/10000000000) (65592709/10000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5876602847/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6053468443/10000000000) := sin_encl2 _ (1309/2048) (iadd (5876602847/10000000000) (6053468443/10000000000) (imul_nn (1491213833/2500000000) (2982607979/5000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-17650497/2000000000) (17650497/2000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1235631529/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2623365293/5000000000) := imul_nn (1235631529/2500000000) (2623365293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (57014871/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (30665543/78125000) := imul_nn (57014871/156250000) (30665543/78125000) hp2 hs2 (by norm_num)
  have hS2 : (3735631529/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7623365293/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (57014871/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (30665543/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (260949/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269995/262144) := imul_nn (260949/262144) (269995/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1037/1024) (4523/262144) (by norm_num) hx3
  have hc3 : (5148616769/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5442121281/10000000000) := cos_encl2 _ (1037/1024) (isub (5148616769/10000000000) (5442121281/10000000000) (imul_nn (1323743723/2500000000) (2647881579/5000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-146358123/10000000000) (146358123/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4194993957/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4286997709/5000000000) := sin_encl2 _ (1037/1024) (iadd (4194993957/5000000000) (4286997709/5000000000) (imul_nn (4240680177/5000000000) (4241311489/5000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-2284311/250000000) (2284311/250000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1209593889/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (342355689/1250000000) := imul_nn (1209593889/5000000000) (342355689/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1971107691/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1078754389/2500000000) := imul_nn (1971107691/5000000000) (1078754389/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8680856947/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8992788049/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3795583563/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (412010353/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1317025/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1362783/1048576) := imul_nn (1317025/1048576) (1362783/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2617/2048) (22879/1048576) (by norm_num) hx4
  have hc4 : (669583233/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (309680929/1000000000) := cos_encl2 _ (2617/2048) (isub (669583233/2500000000) (309680929/1000000000) (imul_nn (577445479/2000000000) (2887914827/10000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-208894463/10000000000) (208894463/10000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1901725901/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9636931943/10000000000) := sin_encl2 _ (2617/2048) (iadd (1901725901/2000000000) (9636931943/10000000000) (imul_nn (7657313/8000000) (4786960099/5000000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-12602349/2000000000) (12602349/2000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (206527637/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (325512099/2500000000) := imul_nn (206527637/2000000000) (325512099/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1833038343/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4051832259/10000000000) := imul_nn (1833038343/5000000000) (4051832259/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18394352079/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9643812247/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2814310953/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12292039319/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3616429593/5000000000) (-359264689/625000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2550469301/2500000000) (5761893431/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (206527637/500000000) (325512099/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3549785379/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (5491872711/5000000000) := iadd (3549785379/5000000000) (5491872711/5000000000) (iadd (1484509009/5000000000) (2887775919/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16669881571/10000000000) (4520536991/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-921902949/2000000000) (-3517888691/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (1833038343/1250000000) (4051832259/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1990220613/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1605471193/2000000000) := isub (1990220613/5000000000) (1605471193/2000000000) (isub (10093885131/5000000000) (22691662709/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3549785379/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1990220613/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (5/8) (11/16) (15/16) (7053953/16777216) (3549785379/5000000000) (1990220613/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/8) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/8) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (39717/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (42587/65536) := imul_nn (39717/65536) (42587/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (643/1024) (1435/65536) (by norm_num) hx2
  have hc2 : (7961880231/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8221089593/10000000000) := cos_encl2 _ (643/1024) (isub (7961880231/10000000000) (8221089593/10000000000) (imul_nn (505657183/625000000) (505778431/625000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-128634697/10000000000) (128634697/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5696102629/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1512975399/2500000000) := sin_encl2 _ (643/1024) (iadd (5696102629/10000000000) (1512975399/2500000000) (imul_nn (2936648977/5000000000) (5874706271/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-7087813/400000000) (7087813/400000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4734161209/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5104713453/10000000000) := imul_nn (4734161209/10000000000) (5104713453/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3386922099/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (234862599/625000000) := imul_nn (3386922099/10000000000) (234862599/625000000) hp2 hs2 (by norm_num)
  have hS2 : (14734161209/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15104713453/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3386922099/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (234862599/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (251989/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269995/262144) := imul_nn (251989/262144) (269995/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2039/2048) (9003/262144) (by norm_num) hx3
  have hc3 : (5148567089/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (716015459/1250000000) := cos_encl2 _ (2039/2048) (isub (5148567089/10000000000) (716015459/1250000000) (imul_nn (5436741287/10000000000) (2719974737/5000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-144087099/5000000000) (144087099/5000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2049777083/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4288856509/5000000000) := sin_encl2 _ (2039/2048) (iadd (2049777083/2500000000) (4288856509/5000000000) (imul_nn (8385936431/10000000000) (8390884919/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-186828099/10000000000) (186828099/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (564657767/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2691483207/10000000000) := imul_nn (564657767/2500000000) (2691483207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3596876663/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4030424597/10000000000) := imul_nn (3596876663/10000000000) (4030424597/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16992792277/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (889809833/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3491899381/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7788226181/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-5561311457/10000000000) (-4248198069/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1527705979/2500000000) (1460292409/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (1693973301/2500000000) (8074449621/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (7325405663/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (11127713597/10000000000) := iadd (7325405663/10000000000) (11127713597/10000000000) (iadd (549512459/10000000000) (381657997/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7434346621/5000000000) (16683934369/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1216910341/5000000000) (-174594969/1000000000) hM hI3 (by norm_num)
  have f3 := icmul (10790629989/10000000000) (12091273791/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4523369141/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (4163562531/5000000000) := isub (4523369141/10000000000) (4163562531/5000000000) (isub (4153660733/2500000000) (19117755051/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7325405663/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4523369141/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (11/16) (3/4) (15/16) (7883139/16777216) (7325405663/10000000000) (4523369141/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (15/16) ≤ t) (h4 : t ≤ (31/32)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (31/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (681367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704105/1048576) := imul_nn (681367/1048576) (704105/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1353/2048) (11369/1048576) (by norm_num) hx2
  have hc2 : (782897353/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7962500249/10000000000) := cos_encl2 _ (1353/2048) (isub (782897353/1000000000) (7962500249/10000000000) (imul_nn (3947752417/5000000000) (1579193789/2000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-8316413/1250000000) (8316413/1250000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3025143833/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3110934821/5000000000) := sin_encl2 _ (1353/2048) (iadd (3025143833/5000000000) (3110934821/5000000000) (imul_nn (1227179663/2000000000) (6136258993/10000000000) pt18.2 hd2.1 (by norm_num)) (imul_px (-85610649/10000000000) (85610649/10000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (243061743/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1290760937/2500000000) := imul_nn (243061743/500000000) (1290760937/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (939199411/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (806876839/2000000000) := imul_nn (939199411/2500000000) (806876839/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (743061743/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3790760937/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (939199411/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (806876839/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (269869/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (278995/262144) := imul_nn (269869/262144) (278995/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (67/64) (4563/262144) (by norm_num) hx3
  have hc3 : (37900929/78125000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5153509433/10000000000) := cos_encl2 _ (67/64) (isub (37900929/78125000) (5153509433/10000000000) (imul_nn (5002035229/10000000000) (1250698279/2500000000) pt19.1 hd3.1 (by norm_num)) (imul_px (-150716317/10000000000) (150716317/10000000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4285124087/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8745721769/10000000000) := sin_encl2 _ (67/64) (iadd (4285124087/5000000000) (8745721769/10000000000) (imul_nn (8657329111/10000000000) (135291263/156250000) pt19.2 hd3.1 (by norm_num)) (imul_px (-87080937/10000000000) (87080937/10000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2279496017/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (648399101/2500000000) := imul_nn (2279496017/10000000000) (648399101/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4026914523/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2200720967/5000000000) := imul_nn (4026914523/10000000000) (2200720967/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17140730877/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2219580019/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7783712167/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8435826129/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1362735/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1408209/1048576) := imul_nn (1362735/1048576) (1408209/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1353/1024) (22737/1048576) (by norm_num) hx4
  have hc4 : (70580069/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1339693759/5000000000) := cos_encl2 _ (1353/1024) (isub (70580069/312500000) (1339693759/5000000000) (imul_nn (2468684611/10000000000) (493853023/2000000000) pt20.1 hd4.1 (by norm_num)) (imul_px (-210122403/10000000000) (210122403/10000000000) pt20.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4817260593/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2435971219/2500000000) := sin_encl2 _ (1353/1024) (iadd (4817260593/5000000000) (2435971219/2500000000) (imul_nn (9688063973/10000000000) (9690342089/10000000000) pt20.2 hd4.1 (by norm_num)) (imul_px (-53542787/10000000000) (53542787/10000000000) pt20.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (870794497/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (35204503/312500000) := imul_nn (870794497/10000000000) (35204503/312500000) hp4 hc4 (by norm_num)
  have hi4 : (3714614549/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1024200111/2500000000) := imul_nn (3714614549/10000000000) (1024200111/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (9005762687/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2360398031/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2874581679/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12532626573/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5 : (1582141/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1635267/1048576) := imul_nn (1582141/1048576) (1635267/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1571/1024) (26563/1048576) (by norm_num) hx5
  have hc5 : (56406203/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (154809819/2500000000) := cos_encl2 _ (1571/1024) (isub (56406203/5000000000) (154809819/2500000000) (imul_nn (91491777/2500000000) (183042287/5000000000) pt21.1 hd5.1 (by norm_num)) (imul_px (-126577351/5000000000) (126577351/5000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4990408261/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5001285339/5000000000) := sin_encl2 _ (1571/1024) (iadd (4990408261/5000000000) (5001285339/5000000000) (imul_nn (4995045171/5000000000) (4996648429/5000000000) pt21.2 hd5.1 (by norm_num)) (imul_px (-463691/500000000) (463691/500000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (2331819/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2264657/100000000) := imul_nn (2331819/625000000) (2264657/100000000) hp5 hc5 (by norm_num)
  have hi5 : (3300836677/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (457262493/1250000000) := imul_nn (3300836677/10000000000) (457262493/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (9024417239/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4777412487/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14799163393/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16190726517/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-7166118731/10000000000) (-2820130387/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (10839231/7812500) (7842383157/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (2331819/125000000) (2264657/20000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6894642469/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (279420851/250000000) := iadd (6894642469/10000000000) (279420851/250000000) (iadd (6708096949/10000000000) (502225277/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16920782323/10000000000) (4628118347/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1517880611/2500000000) (-3613077/7812500) hM hI5 (by norm_num)
  have f3 := icmul (3300836677/2000000000) (457262493/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3255021163/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (8079812447/10000000000) := isub (3255021163/10000000000) (8079812447/10000000000) (isub (21545520883/10000000000) (3072999479/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6894642469/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3255021163/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (5/8) (11/16) (31/32) (383481/1048576) (6894642469/10000000000) (3255021163/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (31/32) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (351855/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (351855/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (5777/524288) (by norm_num) hx2
  have hc2 : (3846192271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7831790559/10000000000) := cos_encl2 _ (1397/2048) (isub (3846192271/5000000000) (7831790559/10000000000) (imul_nn (3880925969/5000000000) (7762323163/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-17366849/2500000000) (17366849/2500000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3109277963/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (24960941/39062500) := sin_encl2 _ (1397/2048) (iadd (3109277963/5000000000) (24960941/39062500) (imul_nn (6304087049/10000000000) (6304469773/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-85531123/10000000000) (85531123/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1194105707/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2539144491/5000000000) := imul_nn (1194105707/2500000000) (2539144491/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3861280247/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4143403849/10000000000) := imul_nn (3861280247/10000000000) (4143403849/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3694105707/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7539144491/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3861280247/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4143403849/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1115979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1152181/1048576) := imul_nn (1115979/1048576) (1152181/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2215/2048) (18101/1048576) (by norm_num) hx3
  have hc3 : (2273298253/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4852042667/10000000000) := cos_encl2 _ (2215/2048) (isub (2273298253/5000000000) (4852042667/10000000000) (imul_nn (4698969469/10000000000) (587458713/1250000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-152372963/10000000000) (152372963/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1748879399/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (69593499/78125000) := sin_encl2 _ (2215/2048) (iadd (1748879399/2000000000) (69593499/78125000) (imul_nn (176510497/200000000) (8826840017/10000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-16225571/2000000000) (16225571/2000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2136315673/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1220938913/5000000000) := imul_nn (2136315673/10000000000) (1220938913/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4108742073/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2241547603/5000000000) := imul_nn (4108742073/10000000000) (2241547603/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16912738501/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2190020851/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (99625279/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1725299811/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (88013/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90867/65536) := imul_nn (88013/65536) (90867/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2795/2048) (1427/65536) (by norm_num) hx4
  have hc4 : (1832330953/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1129544913/5000000000) := cos_encl2 _ (2795/2048) (isub (1832330953/10000000000) (1129544913/5000000000) (imul_nn (1022733941/5000000000) (2045952897/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-213136929/10000000000) (213136929/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9741596887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9833015693/10000000000) := sin_encl2 _ (2795/2048) (iadd (9741596887/10000000000) (9833015693/10000000000) (imul_nn (9786146063/10000000000) (9788466517/10000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-5568647/1250000000) (5568647/1250000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (141291987/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (949830619/10000000000) := imul_nn (141291987/2000000000) (949830619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3755897863/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (82685507/200000000) := imul_nn (3755897863/10000000000) (82685507/200000000) hp4 hs4 (by norm_num)
  have hS4 : (4404799609/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18469997427/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11725920183/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2552154881/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1688001/1048576) := imul_nn (1634879/1048576) (1688001/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3245/2048) (26561/1048576) (by norm_num) hx5
  have hc5 : (-390040779/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116566591/10000000000) := cos_encl2 _ (3245/2048) (isub (-390040779/10000000000) (116566591/10000000000) (imul_py (-17094879/1250000000) (-34178789/2500000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-253281747/10000000000) (253281747/10000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (499619637/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5001264493/5000000000) := sin_encl2 _ (3245/2048) (iadd (499619637/500000000) (5001264493/5000000000) (imul_nn (9995856921/10000000000) (1999812961/2000000000) pt27.2 hd5.1 (by norm_num)) (imul_nx (-3464181/10000000000) (3464181/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-71322073/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (21315133/5000000000) := imul_px (-71322073/5000000000) (21315133/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1652332571/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (457260587/1250000000) := imul_nn (1652332571/5000000000) (457260587/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1747655429/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18512627693/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (601223413/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16418859101/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1388447077/2000000000) (-1092284643/2000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (14560879533/10000000000) (16418859101/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-71322073/1000000000) (21315133/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3452711709/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (698161701/625000000) := iadd (3452711709/5000000000) (698161701/625000000) (iadd (1904661037/2500000000) (5478717943/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (264537687/156250000) (18512627693/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-6157072163/10000000000) (-2348528957/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (1652332571/1000000000) (457260587/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1668523201/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (4073187073/5000000000) := isub (1668523201/5000000000) (4073187073/5000000000) (isub (10813734941/5000000000) (1541856241/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3452711709/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1668523201/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (5/8) (11/16) (1) (383481/1048576) (3452711709/5000000000) (1668523201/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (15/16) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (340591/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (340591/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1375/2048) (11409/524288) (by norm_num) hx2
  have hc2 : (7692375197/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7964966587/10000000000) := cos_encl2 _ (1375/2048) (isub (7692375197/10000000000) (7964966587/10000000000) (imul_nn (7827743987/10000000000) (7829597797/10000000000) pt28.1 hd2.1 (by norm_num)) (imul_px (-13536879/1000000000) (13536879/1000000000) pt28.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (189027219/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (798887839/1250000000) := sin_encl2 _ (1375/2048) (iadd (189027219/312500000) (798887839/1250000000) (imul_nn (6219250421/10000000000) (6220723299/10000000000) pt28.2 hd2.1 (by norm_num)) (imul_px (-170379413/10000000000) (170379413/10000000000) pt28.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2286956297/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (989135847/2000000000) := imul_nn (2286956297/5000000000) (989135847/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (449584923/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (793684283/2000000000) := imul_nn (449584923/1250000000) (793684283/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7286956297/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2989135847/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (449584923/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (793684283/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (1079979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1152341/1048576) := imul_nn (1079979/1048576) (1152341/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (545/512) (36181/1048576) (by norm_num) hx3
  have hc3 : (71018513/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2575789443/5000000000) := cos_encl2 _ (545/512) (isub (71018513/156250000) (2575789443/5000000000) (imul_nn (4846938323/10000000000) (969965079/2000000000) pt29.1 hd3.1 (by norm_num)) (imul_px (-301753491/10000000000) (301753491/10000000000) pt29.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8572689661/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2228145259/2500000000) := sin_encl2 _ (545/512) (iadd (8572689661/10000000000) (2228145259/2500000000) (imul_nn (1748006471/2000000000) (4372619171/5000000000) pt29.2 hd3.1 (by norm_num)) (imul_px (-83671347/5000000000) (83671347/5000000000) pt29.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (996966291/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (302572641/1250000000) := imul_nn (996966291/5000000000) (302572641/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (235047719/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2093884801/5000000000) := imul_nn (235047719/625000000) (2093884801/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2070980647/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17366260363/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (919680361/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8156191017/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1362365/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1362365/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1375/1024) (45635/1048576) (by norm_num) hx4
  have hc4 : (1834435553/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (335558039/1250000000) := cos_encl2 _ (1375/1024) (isub (1834435553/10000000000) (335558039/1250000000) (imul_nn (451675907/2000000000) (226052033/1000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-211971991/5000000000) (211971991/5000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2408386781/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9839532227/10000000000) := sin_encl2 _ (1375/1024) (iadd (2408386781/2500000000) (9839532227/10000000000) (imul_nn (4865963533/5000000000) (1948230457/2000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-49189971/5000000000) (49189971/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1037713/16000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (258750739/2500000000) := imul_nn (1037713/16000000) (258750739/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (681194351/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3793660019/10000000000) := imul_nn (681194351/2000000000) (3793660019/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17216415801/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18401263319/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10763414643/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2987462759/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1437598697/2500000000) (-86082079/200000000) hM hS4 (by norm_num)
  have e2 := imul_nn (10090701227/10000000000) (2987462759/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (1037713/4000000) (258750739/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6934588939/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1178575891/1000000000) := iadd (6934588939/10000000000) (1178575891/1000000000) (iadd (4340306439/10000000000) (3822873543/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16140389813/10000000000) (18401263319/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-3734328449/10000000000) (-134542683/500000000) hM hI4 (by norm_num)
  have f3 := icmul (681194351/500000000) (3793660019/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3656603397/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (2127926187/2500000000) := isub (3656603397/10000000000) (2127926187/2500000000) (isub (18831243473/10000000000) (2766948971/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6934588939/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3656603397/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (11/16) (3/4) (1) (808563/2097152) (6934588939/10000000000) (3656603397/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/8) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  rcases le_total t (15/16) with g1 | g1
  · 
    rcases le_total σ (11/16) with g2 | g2
    · 
      rcases le_total t (29/32) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (11/16) with g4 | g4
    · 
      rcases le_total t (31/32) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (5/8) ≤ s.re → s.re ≤ (3/4) → (7/8) ≤ |s.im| → |s.im| ≤ (1) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c26
end EM

#print axioms EM.RB_T100_c26.zeta_ne_zero_rect
