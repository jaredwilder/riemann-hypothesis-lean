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

namespace RB_T110_c10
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

theorem pt0 : ((134792001/156250000) ≤ Real.cos (543/1024) ∧ Real.cos (543/1024) ≤ (1725337613/2000000000)) ∧ ((5057692461/10000000000) ≤ Real.sin (543/1024) ∧ Real.sin (543/1024) ≤ (2528846231/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3336077721/5000000000) ≤ Real.cos (1721/2048) ∧ Real.cos (1721/2048) ≤ (6672155443/10000000000)) ∧ ((3724323487/5000000000) ≤ Real.sin (1721/2048) ∧ Real.sin (1721/2048) ≤ (297945879/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((19094569/39062500) ≤ Real.cos (2171/2048) ∧ Real.cos (2171/2048) ≤ (977641933/2000000000)) ∧ ((1090480157/1250000000) ≤ Real.sin (2171/2048) ∧ Real.sin (2171/2048) ≤ (8723841257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((3333355829/10000000000) ≤ Real.cos (2521/2048) ∧ Real.cos (2521/2048) ≤ (333335583/1000000000)) ∧ ((4714041231/5000000000) ≤ Real.sin (2521/2048) ∧ Real.sin (2521/2048) ≤ (9428082463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1988563807/10000000000) ≤ Real.cos (2807/2048) ∧ Real.cos (2807/2048) ≤ (62142619/312500000)) ∧ ((9800286423/10000000000) ≤ Real.sin (2807/2048) ∧ Real.sin (2807/2048) ≤ (1225035803/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((8566827247/10000000000) ≤ Real.cos (555/1024) ∧ Real.cos (555/1024) ≤ (535426703/625000000)) ∧ ((5158436867/10000000000) ≤ Real.sin (555/1024) ∧ Real.sin (555/1024) ≤ (1289609217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((6529109923/10000000000) ≤ Real.cos (55/64) ∧ Real.cos (55/64) ≤ (1632277481/2500000000)) ∧ ((3787173207/5000000000) ≤ Real.sin (55/64) ∧ Real.sin (55/64) ≤ (1514869283/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((584763227/1250000000) ≤ Real.cos (555/512) ∧ Real.cos (555/512) ≤ (4678105817/10000000000)) ∧ ((4419143751/5000000000) ≤ Real.sin (555/512) ∧ Real.sin (555/512) ≤ (8838287503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((3069696057/10000000000) ≤ Real.cos (1289/1024) ∧ Real.cos (1289/1024) ≤ (1534848029/5000000000)) ∧ ((297412287/312500000) ≤ Real.sin (1289/1024) ∧ Real.sin (1289/1024) ≤ (1903438637/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((1686196899/10000000000) ≤ Real.cos (1435/1024) ∧ Real.cos (1435/1024) ≤ (16861969/100000000)) ∧ ((4928405929/5000000000) ≤ Real.sin (1435/1024) ∧ Real.sin (1435/1024) ≤ (9856811859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((8596905231/10000000000) ≤ Real.cos (549/1024) ∧ Real.cos (549/1024) ≤ (537306577/625000000)) ∧ ((5108152351/10000000000) ≤ Real.sin (549/1024) ∧ Real.sin (549/1024) ≤ (159629761/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((1650691411/2500000000) ≤ Real.cos (435/512) ∧ Real.cos (435/512) ≤ (1320553129/2000000000)) ∧ ((7510225419/10000000000) ≤ Real.sin (435/512) ∧ Real.sin (435/512) ≤ (375511271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((478135591/1000000000) ≤ Real.cos (549/512) ∧ Real.cos (549/512) ≤ (4781355911/10000000000)) ∧ ((4391430167/5000000000) ≤ Real.sin (549/512) ∧ Real.sin (549/512) ≤ (1756572067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((3204148749/10000000000) ≤ Real.cos (2549/2048) ∧ Real.cos (2549/2048) ≤ (2563319/8000000)) ∧ ((9472773131/10000000000) ≤ Real.sin (2549/2048) ∧ Real.sin (2549/2048) ≤ (2368193283/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((6387454479/10000000000) ≤ Real.cos (899/1024) ∧ Real.cos (899/1024) ≤ (79843181/125000000)) ∧ ((384709063/500000000) ≤ Real.sin (899/1024) ∧ Real.sin (899/1024) ≤ (7694181261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((2808345229/10000000000) ≤ Real.cos (1317/1024) ∧ Real.cos (1317/1024) ≤ (280834523/1000000000)) ∧ ((9597562037/10000000000) ≤ Real.sin (1317/1024) ∧ Real.sin (1317/1024) ≤ (4798781019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((10798707/78125000) ≤ Real.cos (2933/2048) ∧ Real.cos (2933/2048) ≤ (1382234497/10000000000)) ∧ ((2476002673/2500000000) ≤ Real.sin (2933/2048) ∧ Real.sin (2933/2048) ≤ (9904010693/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((156199103/10000000000) ≤ Real.cos (3185/2048) ∧ Real.cos (3185/2048) ≤ (2440611/156250000)) ∧ ((9998780017/10000000000) ≤ Real.sin (3185/2048) ∧ Real.sin (3185/2048) ≤ (4999390009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((1055120937/1250000000) ≤ Real.cos (1159/2048) ∧ Real.cos (1159/2048) ≤ (8440967497/10000000000)) ∧ ((2680954481/5000000000) ≤ Real.sin (1159/2048) ∧ Real.sin (1159/2048) ≤ (5361908963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((155994629/250000000) ≤ Real.cos (1837/2048) ∧ Real.cos (1837/2048) ≤ (6239785161/10000000000)) ∧ ((7814414959/10000000000) ≤ Real.sin (1837/2048) ∧ Real.sin (1837/2048) ≤ (97680187/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((849997291/2000000000) ≤ Real.cos (1159/1024) ∧ Real.cos (1159/1024) ≤ (531248307/1250000000)) ∧ ((4525969927/5000000000) ≤ Real.sin (1159/1024) ∧ Real.sin (1159/1024) ≤ (1810387971/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((508034487/2000000000) ≤ Real.cos (2691/2048) ∧ Real.cos (2691/2048) ≤ (635043109/2500000000)) ∧ ((4835998449/5000000000) ≤ Real.sin (2691/2048) ∧ Real.sin (2691/2048) ≤ (9671996899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((8472239853/10000000000) ≤ Real.cos (1147/2048) ∧ Real.cos (1147/2048) ≤ (4236119927/5000000000)) ∧ ((664044801/1250000000) ≤ Real.sin (1147/2048) ∧ Real.sin (1147/2048) ≤ (5312358409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((6312012609/10000000000) ≤ Real.cos (909/1024) ∧ Real.cos (909/1024) ≤ (631201261/1000000000)) ∧ ((775619087/1000000000) ≤ Real.sin (909/1024) ∧ Real.sin (909/1024) ≤ (7756190871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((4360164379/10000000000) ≤ Real.cos (2293/2048) ∧ Real.cos (2293/2048) ≤ (218008219/500000000)) ∧ ((8999387011/10000000000) ≤ Real.sin (2293/2048) ∧ Real.sin (2293/2048) ≤ (2249846753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((2672165247/10000000000) ≤ Real.cos (2663/2048) ∧ Real.cos (2663/2048) ≤ (20876291/78125000)) ∧ ((1204545641/1250000000) ≤ Real.sin (2663/2048) ∧ Real.sin (2663/2048) ≤ (9636365129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((24643353/200000000) ≤ Real.cos (741/512) ∧ Real.cos (741/512) ≤ (1232167651/10000000000)) ∧ ((1984759561/2000000000) ≤ Real.sin (741/512) ∧ Real.sin (741/512) ≤ (4961898903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (121/160) ≤ t) (h4 : t ≤ (99/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/160) ≤ t ∧ t ≤ (99/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (549655/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (562409/1048576) := imul_nn (549655/1048576) (562409/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (543/1024) (6377/1048576) (by norm_num) hx2
  have hc2 : (1719153953/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (541090427/625000000) := cos_encl2 _ (543/1024) (isub (1719153953/2000000000) (541090427/625000000) (imul_nn (2156632133/2500000000) (1725337613/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-30758767/10000000000) (30758767/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2502567513/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2555078183/5000000000) := sin_encl2 _ (543/1024) (iadd (2502567513/5000000000) (2555078183/5000000000) (imul_nn (505759893/1000000000) (2528846231/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-1639497/312500000) (1639497/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (237915363/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3060870403/5000000000) := imul_nn (237915363/400000000) (3060870403/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3463327163/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (28229899/78125000) := imul_nn (3463327163/10000000000) (28229899/78125000) hp2 hs2 (by norm_num)
  have hS2 : (637915363/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8060870403/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3463327163/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (28229899/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (871183/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (891121/1048576) := imul_nn (871183/1048576) (891121/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1721/2048) (9969/1048576) (by norm_num) hx3
  have hc3 : (3300519141/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3371485533/5000000000) := cos_encl2 _ (1721/2048) (isub (3300519141/5000000000) (3371485533/5000000000) (imul_nn (1334370781/2000000000) (6672155443/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-70815623/10000000000) (70815623/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7384876967/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7512080353/10000000000) := sin_encl2 _ (1721/2048) (iadd (7384876967/10000000000) (7512080353/10000000000) (imul_nn (1489662069/2000000000) (297945879/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-31716689/5000000000) (31716689/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3682489163/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (243316081/625000000) := imul_nn (3682489163/10000000000) (243316081/625000000) hp3 hc3 (by norm_num)
  have hi3 : (4119765443/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (27106893/62500000) := imul_nn (4119765443/10000000000) (27106893/62500000) hp3 hs3 (by norm_num)
  have hS3 : (9815186619/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10007399051/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3791546303/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (248454061/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (137351/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140537/131072) := imul_nn (137351/131072) (140537/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2171/2048) (1593/131072) (by norm_num) hx4
  have hc4 : (4781822343/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (998847193/2000000000) := cos_encl2 _ (2171/2048) (isub (4781822343/10000000000) (998847193/2000000000) (imul_nn (4887848643/10000000000) (977641933/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1060263/100000000) (1060263/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2165946871/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8783250727/10000000000) := sin_encl2 _ (2171/2048) (iadd (2165946871/2500000000) (8783250727/10000000000) (imul_nn (4361598477/5000000000) (8723841257/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-5940947/1000000000) (5940947/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2289543657/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1248559289/5000000000) := imul_nn (2289543657/10000000000) (1248559289/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2074117173/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4391626411/10000000000) := imul_nn (2074117173/5000000000) (4391626411/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4383983379/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (562797917/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1466415869/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12342156363/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (319059/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326317/262144) := imul_nn (319059/262144) (326317/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2521/2048) (3629/262144) (by norm_num) hx5
  have hc5 : (1601259209/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3463873833/10000000000) := cos_encl2 _ (2521/2048) (isub (1601259209/5000000000) (3463873833/10000000000) (imul_nn (3333036421/10000000000) (333335583/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-130518003/10000000000) (130518003/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9381033613/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1184278487/1250000000) := sin_encl2 _ (2521/2048) (iadd (9381033613/10000000000) (1184278487/1250000000) (imul_nn (4713589523/5000000000) (9428082463/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-46145433/10000000000) (46145433/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (136195779/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1549092073/10000000000) := imul_nn (136195779/1000000000) (1549092073/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (39895389/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2118502583/5000000000) := imul_nn (39895389/100000000) (2118502583/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4656374937/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24061008753/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3930216463/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16579161529/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1420839/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1453529/1048576) := imul_nn (1420839/1048576) (1453529/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2807/2048) (16345/1048576) (by norm_num) hx6
  have hc6 : (367111449/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2141328779/10000000000) := cos_encl2 _ (2807/2048) (isub (367111449/2000000000) (2141328779/10000000000) (imul_nn (248540277/1250000000) (62142619/312500000) pt12.1 hd6.1 (by norm_num)) (imul_px (-152764971/10000000000) (152764971/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884049219/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9831283773/10000000000) := sin_encl2 _ (2807/2048) (iadd (4884049219/5000000000) (9831283773/10000000000) (imul_nn (9799095787/10000000000) (1225035803/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30997349/10000000000) (30997349/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (708557221/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (874194101/10000000000) := imul_nn (708557221/10000000000) (874194101/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (471332119/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (125425191/312500000) := imul_nn (471332119/1250000000) (125425191/312500000) hp6 hs6 (by norm_num)
  have hS6 : (11995215953/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12467601427/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4872880701/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20592767641/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-12467601427/10000000000) (-2249102991/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (368511603/250000000) (15927218723/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (2125671663/5000000000) (2622582303/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (6524206019/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4963434187/5000000000) := iadd (6524206019/10000000000) (4963434187/5000000000) (iadd (2272862693/10000000000) (585212971/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (566961379/312500000) (9642910479/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10296383821/10000000000) (-4568325657/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (1413996357/625000000) (376275573/156250000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (319777877/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6958263067/10000000000) := isub (319777877/1000000000) (6958263067/10000000000) (isub (13639707721/5000000000) (29582204779/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6524206019/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (319777877/1000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (99/128) (856159/2097152) (6524206019/10000000000) (319777877/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (99/128) ≤ t) (h4 : t ≤ (253/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (99/128) ≤ t ∧ t ≤ (253/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (561999/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574641/1048576) := imul_nn (561999/1048576) (574641/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (555/1024) (6321/1048576) (by norm_num) hx2
  have hc2 : (853557563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859792321/1000000000) := cos_encl2 _ (555/1024) (isub (853557563/1000000000) (859792321/1000000000) (imul_nn (1070833949/1250000000) (535426703/625000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-15547981/5000000000) (15547981/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1276675201/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1042015841/2000000000) := sin_encl2 _ (555/1024) (iadd (1276675201/2500000000) (1042015841/2000000000) (imul_nn (5158343141/10000000000) (1289609217/2500000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-51642337/10000000000) (51642337/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1181246491/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (151991281/250000000) := imul_nn (1181246491/2000000000) (151991281/250000000) hp2 hc2 (by norm_num)
  have hi2 : (353360609/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (736816641/2000000000) := imul_nn (353360609/1000000000) (736816641/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3181246491/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (401991281/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (353360609/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (736816641/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (890983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (911257/1048576) := imul_nn (890983/1048576) (911257/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (55/64) (10137/1048576) (by norm_num) hx3
  have hc3 : (6455580611/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1320466827/2000000000) := cos_encl2 _ (55/64) (isub (6455580611/10000000000) (1320466827/2000000000) (imul_nn (3264402411/5000000000) (1632277481/2500000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-73224211/10000000000) (73224211/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (300434919/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (763746591/1000000000) := sin_encl2 _ (55/64) (iadd (300434919/400000000) (763746591/1000000000) (imul_nn (757399247/1000000000) (1514869283/2000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-12623899/2000000000) (12623899/2000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3601343399/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3811860503/10000000000) := imul_nn (3601343399/10000000000) (3811860503/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (261878389/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2204747143/5000000000) := imul_nn (261878389/625000000) (2204747143/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9753787927/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19891511743/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3861830157/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8093577491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1123999/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1149281/1048576) := imul_nn (1123999/1048576) (1149281/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (555/512) (12641/1048576) (by norm_num) hx4
  have hc4 : (457121681/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2392327441/5000000000) := cos_encl2 _ (555/512) (isub (457121681/1000000000) (2392327441/5000000000) (imul_nn (37422127/80000000) (4678105817/10000000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-21309813/2000000000) (21309813/2000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8781248833/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4447341963/5000000000) := sin_encl2 _ (555/512) (iadd (8781248833/10000000000) (4447341963/5000000000) (imul_nn (1104705657/1250000000) (8838287503/10000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-56396423/10000000000) (56396423/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1094352707/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (598082003/2500000000) := imul_nn (1094352707/5000000000) (598082003/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (840895003/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (277958939/625000000) := imul_nn (840895003/2000000000) (277958939/625000000) hp4 hs4 (by norm_num)
  have hS4 : (5424070317/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4456767951/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11928135329/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2508184103/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1305267/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1334605/1048576) := imul_nn (1305267/1048576) (1334605/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1289/1024) (14669/1048576) (by norm_num) hx5
  have hc5 : (587251079/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3202836343/10000000000) := cos_encl2 _ (1289/1024) (isub (587251079/2000000000) (3202836343/10000000000) (imul_nn (19183723/62500000) (1534848029/5000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-26628057/2000000000) (26628057/2000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2368329637/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9560136541/10000000000) := sin_encl2 _ (1289/1024) (iadd (2368329637/2500000000) (9560136541/10000000000) (imul_nn (594766369/625000000) (1903438637/2000000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-10735839/2500000000) (10735839/2500000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (62436111/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1432352513/10000000000) := imul_nn (62436111/500000000) (1432352513/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4028785571/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (855084939/2000000000) := imul_nn (4028785571/10000000000) (855084939/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (717031359/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5929048067/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (159569209/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1681634521/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1453131/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1485749/1048576) := imul_nn (1453131/1048576) (1485749/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1435/1024) (16309/1048576) (by norm_num) hx6
  have hc6 : (191585659/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (459876143/2500000000) := cos_encl2 _ (1435/1024) (isub (191585659/1250000000) (459876143/2500000000) (imul_nn (105374559/625000000) (16861969/100000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-19163459/1250000000) (19163459/1250000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9829393403/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (15442247/15625000) := sin_encl2 _ (1435/1024) (iadd (9829393403/10000000000) (15442247/15625000) (imul_nn (1231952453/1250000000) (9856811859/10000000000) pt19.2 hd6.1 (by norm_num)) (imul_px (-26226221/10000000000) (26226221/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (591643339/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (187743711/2500000000) := imul_nn (591643339/10000000000) (187743711/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3794317881/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2017367363/5000000000) := imul_nn (3794317881/10000000000) (2017367363/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (23536646827/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3058395889/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19751238781/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (81449531/39062500) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-3058395889/2500000000) (-3447751/3125000) hM hS6 (by norm_num)
  have e2 := imul_nn (1909543593/1250000000) (659415403/400000000) hT hI6 (by norm_num)
  have e3 := icmul (1774930017/5000000000) (563231133/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3296312611/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9958430939/10000000000) := iadd (3296312611/5000000000) (9958430939/10000000000) (iadd (760691297/2500000000) (8724131/16000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (113775783/62500000) (9672176999/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-81449531/78125000) (-4629196589/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (11382953643/5000000000) (6052102089/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1627055051/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (175099667/250000000) := isub (1627055051/5000000000) (175099667/250000000) (isub (13731259229/5000000000) (14884946983/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3296312611/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1627055051/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (253/320) (856159/2097152) (3296312611/5000000000) (1627055051/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (121/160) ≤ t) (h4 : t ≤ (253/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/160) ≤ t ∧ t ≤ (253/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (549655/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574697/1048576) := imul_nn (549655/1048576) (574697/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (549/1024) (12521/1048576) (by norm_num) hx2
  have hc2 : (1707059221/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (541118841/625000000) := cos_encl2 _ (549/1024) (isub (1707059221/2000000000) (541118841/625000000) (imul_nn (8596292329/10000000000) (537306577/625000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-476533/78125000) (476533/78125000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1001026581/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5210807621/10000000000) := sin_encl2 _ (549/1024) (iadd (1001026581/2000000000) (5210807621/10000000000) (imul_nn (2553894087/5000000000) (159629761/312500000) pt20.2 hd2.1 (by norm_num)) (imul_px (-102655269/10000000000) (102655269/10000000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1444871141/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2995439489/5000000000) := imul_nn (1444871141/2500000000) (2995439489/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (338911363/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (721128971/2000000000) := imul_nn (338911363/1000000000) (721128971/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3944871141/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7995439489/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (338911363/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (721128971/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (870977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (910783/1048576) := imul_nn (870977/1048576) (910783/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (435/512) (19903/1048576) (by norm_num) hx3
  have hc3 : (6459024791/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6745317083/10000000000) := cos_encl2 _ (435/512) (isub (6459024791/10000000000) (6745317083/10000000000) (imul_nn (6601576229/10000000000) (1320553129/2000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-71275719/5000000000) (71275719/5000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7383545573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7635552383/10000000000) := sin_encl2 _ (435/512) (iadd (7383545573/10000000000) (7635552383/10000000000) (imul_nn (938609067/1250000000) (375511271/500000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-125326963/10000000000) (125326963/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3481658281/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3762979289/10000000000) := imul_nn (3481658281/10000000000) (3762979289/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (497501237/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4259610797/10000000000) := imul_nn (497501237/1250000000) (4259610797/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3852228569/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19753858267/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3684561763/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1966313913/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (1099311/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1149393/1048576) := imul_nn (1099311/1048576) (1149393/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (549/512) (25041/1048576) (by norm_num) hx4
  have hc4 : (4570249381/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (998219807/2000000000) := cos_encl2 _ (549/512) (isub (4570249381/10000000000) (998219807/2000000000) (imul_nn (955998501/2000000000) (4781355911/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-52435781/2500000000) (52435781/2500000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8666172537/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4448521849/5000000000) := sin_encl2 _ (549/512) (iadd (8666172537/10000000000) (4448521849/5000000000) (imul_nn (87803559/100000000) (1756572067/2000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-114183363/10000000000) (114183363/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (261933489/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2389747137/10000000000) := imul_nn (261933489/1250000000) (2389747137/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (99336409/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4259920421/10000000000) := imul_nn (99336409/250000000) (4259920421/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21356610757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5535901351/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5671289943/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12125176073/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1275903/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1334273/1048576) := imul_nn (1275903/1048576) (1334273/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2549/2048) (29185/1048576) (by norm_num) hx5
  have hc5 : (2939252109/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1733902151/5000000000) := cos_encl2 _ (2549/2048) (isub (2939252109/10000000000) (1733902151/5000000000) (imul_nn (3202907661/10000000000) (2563319/8000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-2059809/78125000) (2059809/78125000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4689961473/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2390488539/2500000000) := sin_encl2 _ (2549/2048) (iadd (4689961473/5000000000) (2390488539/2500000000) (imul_nn (946910397/1000000000) (2368193283/2500000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-2786907/312500000) (2786907/312500000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (118868293/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1474778839/10000000000) := imul_nn (118868293/1000000000) (1474778839/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3793398417/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4066483117/10000000000) := imul_nn (3793398417/10000000000) (4066483117/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (22545293687/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23618384243/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15135978303/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1619165919/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5535558807/5000000000) (-2465891497/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11446583591/10000000000) (3200382637/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (118868293/200000000) (1474778839/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6318880627/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2062371751/2000000000) := iadd (6318880627/10000000000) (2062371751/2000000000) (iadd (375465977/10000000000) (36724557/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (340997567/200000000) (18673285043/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3794920123/5000000000) (-6621990507/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3793398417/2000000000) (4066483117/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (417431659/1250000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1824033301/2500000000) := isub (417431659/1250000000) (1824033301/2500000000) (isub (23671868857/10000000000) (26263125289/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6318880627/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (417431659/1250000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (253/320) (7134971/16777216) (6318880627/10000000000) (417431659/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (253/320) ≤ t) (h4 : t ≤ (517/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/320) ≤ t ∧ t ≤ (517/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (35915/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (36725/65536) := imul_nn (35915/65536) (36725/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1135/2048) (405/65536) (by norm_num) hx2
  have hc2 : (4235268473/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1707148673/2000000000) := cos_encl2 _ (1135/2048) (isub (4235268473/5000000000) (1707148673/2000000000) (imul_nn (850305897/1000000000) (8503221341/10000000000) pt32.1 hd2.1 (by norm_num)) (imul_px (-4065253/1250000000) (4065253/1250000000) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (520997669/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5315173759/10000000000) := sin_encl2 _ (1135/2048) (iadd (520997669/1000000000) (5315173759/10000000000) (imul_nn (5262524979/10000000000) (526262547/1000000000) pt32.2 hd2.1 (by norm_num)) (imul_px (-52548289/10000000000) (52548289/10000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2930614313/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6035683439/10000000000) := imul_nn (2930614313/5000000000) (6035683439/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1802534167/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (751679259/2000000000) := imul_nn (1802534167/5000000000) (751679259/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7930614313/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16035683439/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1802534167/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (751679259/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (910569/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (930583/1048576) := imul_nn (910569/1048576) (930583/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (899/1024) (10007/1048576) (by norm_num) hx3
  have hc3 : (6313734809/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (258435331/400000000) := cos_encl2 _ (899/1024) (isub (6313734809/10000000000) (258435331/400000000) (imul_nn (1596790901/2500000000) (79843181/125000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-14685759/2000000000) (14685759/2000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (305314909/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1551027883/2000000000) := sin_encl2 _ (899/1024) (iadd (305314909/400000000) (1551027883/2000000000) (imul_nn (7693830879/10000000000) (7694181261/10000000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-30479077/5000000000) (30479077/5000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (352221257/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3730193787/10000000000) := imul_nn (352221257/1000000000) (3730193787/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (133066051/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (279839571/625000000) := imul_nn (133066051/312500000) (279839571/625000000) hp3 hs3 (by norm_num)
  have hS3 : (4845860299/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9882938613/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3931590983/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8235829431/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1149191/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1174265/1048576) := imul_nn (1149191/1048576) (1174265/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2269/2048) (12537/1048576) (by norm_num) hx4
  have hc4 : (4358024663/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1143076117/2500000000) := cos_encl2 _ (2269/2048) (isub (4358024663/10000000000) (1143076117/2500000000) (imul_nn (558125623/1250000000) (4465324147/10000000000) pt34.1 hd4.1 (by norm_num)) (imul_px (-106980321/10000000000) (106980321/10000000000) pt34.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8893646657/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (180021259/200000000) := sin_encl2 _ (2269/2048) (iadd (8893646657/10000000000) (180021259/200000000) (imul_nn (8947035033/10000000000) (4473837287/5000000000) pt34.2 hd4.1 (by norm_num)) (imul_px (-6673547/1250000000) (6673547/1250000000) pt34.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2086628697/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (114307639/500000000) := imul_nn (2086628697/10000000000) (114307639/500000000) hp4 hc4 (by norm_num)
  have hi4 : (212914563/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4500532549/10000000000) := imul_nn (212914563/500000000) (4500532549/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21470069893/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11026015003/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6060736613/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (636818099/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1333937/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1363279/1048576) := imul_nn (1333937/1048576) (1363279/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1317/1024) (14671/1048576) (by norm_num) hx5
  have hc5 : (2673787443/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2942628137/10000000000) := cos_encl2 _ (1317/1024) (isub (2673787443/10000000000) (2942628137/10000000000) (imul_nn (56161407/200000000) (280834523/1000000000) pt35.1 hd5.1 (by norm_num)) (imul_px (-134282907/10000000000) (134282907/10000000000) pt35.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9557330079/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409213649/2500000000) := sin_encl2 _ (1317/1024) (iadd (9557330079/10000000000) (2409213649/2500000000) (imul_nn (9596622637/10000000000) (4798781019/5000000000) pt35.2 hd5.1 (by norm_num)) (imul_px (-19646279/5000000000) (19646279/5000000000) pt35.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (568550303/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (65799191/500000000) := imul_nn (568550303/5000000000) (65799191/500000000) hp5 hc5 (by norm_num)
  have hi5 : (508064219/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (861946813/2000000000) := imul_nn (508064219/1250000000) (861946813/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (22607170499/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11684006913/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8092993489/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3409219209/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1485423/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1517969/1048576) := imul_nn (1485423/1048576) (1517969/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2933/2048) (16273/1048576) (by norm_num) hx6
  have hc6 : (614183147/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1535936247/10000000000) := cos_encl2 _ (2933/2048) (isub (614183147/5000000000) (1535936247/10000000000) (imul_nn (345517011/2500000000) (1382234497/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-614807/40000000) (614807/40000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4940683469/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9925461787/10000000000) := sin_encl2 _ (2933/2048) (iadd (4940683469/5000000000) (9925461787/10000000000) (imul_nn (618926127/625000000) (9904010693/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-10725547/5000000000) (10725547/5000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (474170887/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (313521777/5000000000) := imul_nn (474170887/10000000000) (313521777/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (152575223/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2026027069/5000000000) := imul_nn (152575223/400000000) (2026027069/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (11540670693/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1199752869/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20000367553/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21098150183/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp38 rp39 h1 h2
  have hx7 : (1613151/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1648289/1048576) := imul_nn (1613151/1048576) (1648289/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3185/2048) (17569/1048576) (by norm_num) hx7
  have hc7 : (-11353423/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (40466213/1250000000) := cos_encl2 _ (3185/2048) (isub (-11353423/10000000000) (40466213/1250000000) (imul_nn (156177177/10000000000) (2440611/156250000) pt37.1 hd7.1 (by norm_num)) (imul_px (-837653/50000000) (837653/50000000) pt37.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9994759387/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10001397151/10000000000) := sin_encl2 _ (3185/2048) (iadd (9994759387/10000000000) (10001397151/10000000000) (imul_nn (249934413/250000000) (4999390009/5000000000) pt37.2 hd7.1 (by norm_num)) (imul_px (-2617133/10000000000) (2617133/10000000000) pt37.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-4291193/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (61179187/5000000000) := imul_px (-4291193/10000000000) (61179187/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3554788761/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (472521779/1250000000) := imul_nn (3554788761/10000000000) (472521779/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (23077050193/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12058707877/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11777578157/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4975664883/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-12058707877/10000000000) (-10817367277/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (931164773/500000000) (10048510721/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-30038351/10000000000) (428254309/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (408409327/625000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (10136162783/10000000000) := iadd (408409327/625000000) (10136162783/10000000000) (iadd (6564587583/10000000000) (1855930833/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2280661601/1250000000) (9741174957/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-388723819/312500000) (-5520739761/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (24883521327/10000000000) (3307652453/1250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1412776353/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1407598159/2000000000) := isub (1412776353/5000000000) (1407598159/2000000000) (isub (2928677233/1000000000) (15960756061/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (408409327/625000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1412776353/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (17/32) (517/640) (3170597/8388608) (408409327/625000000) (1412776353/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (517/640) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517/640) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp41 rp42 h1 h2
  have hx2 : (146783/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (149921/262144) := imul_nn (146783/262144) (149921/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1159/2048) (1569/262144) (by norm_num) hx2
  have hc2 : (2102180971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8473059917/10000000000) := cos_encl2 _ (1159/2048) (isub (2102180971/2500000000) (8473059917/10000000000) (imul_nn (527551019/625000000) (8440967497/10000000000) pt40.1 hd2.1 (by norm_num)) (imul_px (-1604621/500000000) (1604621/500000000) pt40.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1062258307/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5412430349/10000000000) := sin_encl2 _ (1159/2048) (iadd (1062258307/2000000000) (5412430349/10000000000) (imul_nn (5361812921/10000000000) (5361908963/10000000000) pt40.2 hd2.1 (by norm_num)) (imul_px (-25260693/5000000000) (25260693/5000000000) pt40.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5881815853/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2995679769/5000000000) := imul_nn (5881815853/10000000000) (2995679769/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3715193789/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (765433421/2000000000) := imul_nn (3715193789/10000000000) (765433421/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15881815853/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7995679769/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3715193789/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (765433421/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (465291/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (475253/524288) := imul_nn (465291/524288) (475253/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1837/2048) (4981/524288) (by norm_num) hx3
  have hc3 : (3082631341/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3157013019/5000000000) := cos_encl2 _ (1837/2048) (isub (3082631341/5000000000) (3157013019/5000000000) (imul_nn (6239503559/10000000000) (6239785161/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-74240877/10000000000) (74240877/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3877390597/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3936848031/5000000000) := sin_encl2 _ (1837/2048) (iadd (3877390597/5000000000) (3936848031/5000000000) (imul_nn (976757787/1250000000) (97680187/125000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-29640551/5000000000) (29640551/5000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (874733659/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3645405697/10000000000) := imul_nn (874733659/2500000000) (3645405697/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (880204913/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1136470467/2500000000) := imul_nn (880204913/2000000000) (1136470467/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19380750489/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3927353047/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4058109177/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8373048973/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (146783/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (149921/131072) := imul_nn (146783/131072) (149921/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1159/1024) (1569/131072) (by norm_num) hx4
  have hc4 : (4141325529/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089585721/2500000000) := cos_encl2 _ (1159/1024) (isub (4141325529/10000000000) (1089585721/2500000000) (imul_nn (4249681957/10000000000) (531248307/1250000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-27089107/2500000000) (27089107/2500000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2250104191/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9102814403/10000000000) := sin_encl2 _ (1159/1024) (iadd (2250104191/2500000000) (9102814403/10000000000) (imul_nn (565705707/625000000) (1810387971/2000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-12718637/2500000000) (12718637/2500000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2026292131/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1089585981/5000000000) := imul_nn (2026292131/10000000000) (1089585981/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4403776893/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4551408287/10000000000) := imul_nn (4403776893/10000000000) (4551408287/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1070352131/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21815937197/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12519995247/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (646222863/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp50 rp51 h1 h2
  have hx5 : (681639/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (696153/524288) := imul_nn (681639/524288) (696153/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2691/2048) (7257/524288) (by norm_num) hx5
  have hc5 : (300756613/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (267404863/1000000000) := cos_encl2 _ (2691/2048) (isub (300756613/1250000000) (267404863/1000000000) (imul_nn (1269964549/5000000000) (635043109/2500000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-66938097/5000000000) (66938097/5000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (60224439/62500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (303348657/312500000) := sin_encl2 _ (2691/2048) (iadd (60224439/62500000) (303348657/312500000) (imul_nn (1934214073/2000000000) (9671996899/10000000000) pt49.2 hd5.1 (by norm_num)) (imul_px (-281281/80000000) (281281/80000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1049297469/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1195871367/10000000000) := imul_nn (1049297469/10000000000) (1195871367/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4202291733/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4341174279/10000000000) := imul_nn (4202291733/10000000000) (4341174279/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (22456340089/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5752952141/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (836114349/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17265631539/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5752952141/5000000000) (-1087728973/1000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (13508472451/10000000000) (712207301/500000000) hT hI5 (by norm_num)
  have e3 := icmul (1049297469/2000000000) (1195871367/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3624527757/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (14953941/16000000) := iadd (3624527757/5000000000) (14953941/16000000) (iadd (2002568169/10000000000) (336685629/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4535128057/2500000000) (9492371033/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-863281577/1000000000) (-1619971551/2000000000) hM hI5 (by norm_num)
  have f3 := icmul (4202291733/2000000000) (4341174279/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1133624647/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6606099171/10000000000) := isub (1133624647/2500000000) (6606099171/10000000000) (isub (26240369983/10000000000) (6904389459/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3624527757/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1133624647/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (33/40) (3751501/8388608) (3624527757/5000000000) (1133624647/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (517/640) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (517/640) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2 : (146783/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (149921/262144) := imul_nn (146783/262144) (149921/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1159/2048) (1569/262144) (by norm_num) hx2
  have hc2 : (2102180971/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8473059917/10000000000) := cos_encl2 _ (1159/2048) (isub (2102180971/2500000000) (8473059917/10000000000) (imul_nn (527551019/625000000) (8440967497/10000000000) pt40.1 hd2.1 (by norm_num)) (imul_px (-1604621/500000000) (1604621/500000000) pt40.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1062258307/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5412430349/10000000000) := sin_encl2 _ (1159/2048) (iadd (1062258307/2000000000) (5412430349/10000000000) (imul_nn (5361812921/10000000000) (5361908963/10000000000) pt40.2 hd2.1 (by norm_num)) (imul_px (-25260693/5000000000) (25260693/5000000000) pt40.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2909228391/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5926820773/10000000000) := imul_nn (2909228391/5000000000) (5926820773/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1837586813/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3785940963/10000000000) := imul_nn (1837586813/5000000000) (3785940963/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7909228391/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15926820773/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1837586813/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3785940963/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp54 rp55 h1 h2
  have hx3 : (465291/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (475253/524288) := imul_nn (465291/524288) (475253/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1837/2048) (4981/524288) (by norm_num) hx3
  have hc3 : (3082631341/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3157013019/5000000000) := cos_encl2 _ (1837/2048) (isub (3082631341/5000000000) (3157013019/5000000000) (imul_nn (6239503559/10000000000) (6239785161/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-74240877/10000000000) (74240877/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3877390597/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3936848031/5000000000) := sin_encl2 _ (1837/2048) (iadd (3877390597/5000000000) (3936848031/5000000000) (imul_nn (976757787/1250000000) (97680187/125000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-29640551/5000000000) (29640551/5000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1719692573/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (111980103/312500000) := imul_nn (1719692573/5000000000) (111980103/312500000) hp3 hc3 (by norm_num)
  have hi3 : (2163061059/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1117128489/2500000000) := imul_nn (2163061059/5000000000) (1117128489/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2407230241/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19510184069/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (62510123/78125000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8254454919/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp56 rp57 h1 h2
  have hx4 : (146783/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (149921/131072) := imul_nn (146783/131072) (149921/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1159/1024) (1569/131072) (by norm_num) hx4
  have hc4 : (4141325529/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089585721/2500000000) := cos_encl2 _ (1159/1024) (isub (4141325529/10000000000) (1089585721/2500000000) (imul_nn (4249681957/10000000000) (531248307/1250000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-27089107/2500000000) (27089107/2500000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2250104191/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9102814403/10000000000) := sin_encl2 _ (1159/1024) (iadd (2250104191/2500000000) (9102814403/10000000000) (imul_nn (565705707/625000000) (1810387971/2000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-12718637/2500000000) (12718637/2500000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1982872829/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (13327981/62500000) := imul_nn (1982872829/10000000000) (13327981/62500000) hp4 hc4 (by norm_num)
  have hi4 : (4309412947/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2226940663/5000000000) := imul_nn (4309412947/10000000000) (2226940663/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (21240714757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21642661029/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12310708691/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2541667249/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-327598873/312500000) (-4978292521/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2486186091/2500000000) (10484377403/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1982872829/2500000000) (13327981/15625000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (57758373/78125000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9057700201/10000000000) := iadd (57758373/78125000) (9057700201/10000000000) (iadd (-134604893/2500000000) (527792361/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17158514889/10000000000) (17855195349/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-6155600369/10000000000) (-2885322349/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (4309412947/2500000000) (2226940663/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (5113634283/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (677314393/1000000000) := isub (5113634283/10000000000) (677314393/1000000000) (isub (22929159587/10000000000) (12005397859/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (57758373/78125000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5113634283/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (33/40) (2052215/4194304) (57758373/78125000) (5113634283/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (253/320) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/320) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (35915/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (37493/65536) := imul_nn (35915/65536) (37493/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1147/2048) (789/65536) (by norm_num) hx2
  have hc2 : (8407669397/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4268098159/5000000000) := cos_encl2 _ (1147/2048) (isub (8407669397/10000000000) (4268098159/5000000000) (imul_nn (8471625861/10000000000) (4236119927/5000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-3997279/625000000) (3997279/625000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1302493639/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5414357269/10000000000) := sin_encl2 _ (1147/2048) (iadd (1302493639/2500000000) (5414357269/10000000000) (imul_nn (663996677/1250000000) (5312358409/10000000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-5099943/500000000) (5099943/500000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5693064997/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (738333061/1250000000) := imul_nn (5693064997/10000000000) (738333061/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (705563513/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (374649207/1000000000) := imul_nn (705563513/2000000000) (374649207/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (15693064997/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1988333061/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (705563513/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (374649207/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (455391/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (475425/524288) := imul_nn (455391/524288) (475425/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (909/1024) (10017/524288) (by norm_num) hx3
  have hc3 : (3081335729/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1292040341/2000000000) := cos_encl2 _ (909/1024) (isub (3081335729/5000000000) (1292040341/2000000000) (imul_nn (6310860553/10000000000) (631201261/1000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-29637819/2000000000) (29637819/2000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7634178473/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (984598453/1250000000) := sin_encl2 _ (909/1024) (iadd (7634178473/10000000000) (984598453/1250000000) (imul_nn (3877387613/5000000000) (7756190871/10000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-120596753/10000000000) (120596753/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3321912643/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3603923273/10000000000) := imul_nn (3321912643/10000000000) (3603923273/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2057555247/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4394187601/10000000000) := imul_nn (2057555247/5000000000) (4394187601/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (475374441/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19510587761/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7642928059/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8140679671/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (1148783/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1199249/1048576) := imul_nn (1148783/1048576) (1199249/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2293/2048) (25233/1048576) (by norm_num) hx4
  have hc4 : (258896257/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2288363103/5000000000) := cos_encl2 _ (2293/2048) (isub (258896257/625000000) (2288363103/5000000000) (imul_nn (2179450969/5000000000) (218008219/500000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-108280913/5000000000) (108280913/5000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8891858057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9104310287/10000000000) := sin_encl2 _ (2293/2048) (iadd (8891858057/10000000000) (9104310287/10000000000) (imul_nn (2249195333/2500000000) (2249846753/2500000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-4196931/400000000) (4196931/400000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1899270709/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1095672343/5000000000) := imul_nn (1899270709/10000000000) (1095672343/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2038466797/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2179580017/5000000000) := imul_nn (2038466797/5000000000) (2179580017/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (20914248349/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21701932447/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11719861653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2499967941/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1303/1024) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (85/64) := imul_nn (1303/1024) (85/64) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2663/2048) (57/2048) (by norm_num) hx5
  have hc5 : (150183167/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (45943201/156250000) := cos_encl2 _ (2663/2048) (isub (150183167/625000000) (45943201/156250000) (imul_nn (166945643/625000000) (20876291/78125000) pt61.1 hd5.1 (by norm_num)) (imul_px (-4190619/156250000) (4190619/156250000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (955826107/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2427684229/2500000000) := sin_encl2 _ (2663/2048) (iadd (955826107/1000000000) (2427684229/2500000000) (imul_nn (9632632857/10000000000) (9636365129/10000000000) pt61.2 hd5.1 (by norm_num)) (imul_px (-74371787/10000000000) (74371787/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (971785531/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (31261769/250000000) := imul_nn (971785531/10000000000) (31261769/250000000) hp5 hc5 (by norm_num)
  have hi5 : (3865521351/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (516219633/1250000000) := imul_nn (3865521351/10000000000) (516219633/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (547150847/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (22952403207/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3896345751/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16629596769/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (1485129/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1550007/1048576) := imul_nn (1485129/1048576) (1550007/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (741/512) (32439/1048576) (by norm_num) hx6
  have hc6 : (924573023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (769586327/5000000000) := cos_encl2 _ (741/512) (isub (924573023/10000000000) (769586327/5000000000) (imul_nn (615789013/5000000000) (1232167651/10000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-307005003/10000000000) (307005003/10000000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4940465189/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980958221/5000000000) := sin_encl2 _ (741/512) (iadd (4940465189/5000000000) (4980958221/5000000000) (imul_nn (4959524507/5000000000) (4961898903/5000000000) pt62.2 hd6.1 (by norm_num)) (imul_px (-9529659/2500000000) (9529659/2500000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (337466737/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (594148041/10000000000) := imul_nn (337466737/10000000000) (594148041/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (450814221/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3845477063/10000000000) := imul_nn (450814221/1250000000) (3845477063/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (22223500617/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1471659453/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4797974193/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2559384229/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp66 rp67 h1 h2
  have hx7 : (1612897/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1683359/1048576) := imul_nn (1612897/1048576) (1683359/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3219/2048) (35231/1048576) (by norm_num) hx7
  have hc7 : (-69159801/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (20386513/625000000) := cos_encl2 _ (3219/2048) (isub (-69159801/2000000000) (20386513/625000000) (imul_py (-1226271/1250000000) (-9804629/10000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-335988837/10000000000) (335988837/10000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9994021149/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (6250203/6250000) := sin_encl2 _ (3219/2048) (iadd (9994021149/10000000000) (6250203/6250000) (imul_nn (249858769/250000000) (9999995189/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-329611/10000000000) (329611/10000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-122988799/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (116012491/10000000000) := imul_px (-122988799/10000000000) (116012491/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (418102209/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1778385583/5000000000) := imul_nn (418102209/1250000000) (1778385583/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11050255909/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (23662563739/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5634178611/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12015922499/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-11091826753/10000000000) (-60431087/62500000) hM hS7 (by norm_num)
  have e2 := imul_nn (17818089857/10000000000) (4956568031/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-860921593/10000000000) (812087437/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (5865341511/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (10969385641/10000000000) := iadd (5865341511/10000000000) (10969385641/10000000000) (iadd (105097861/156250000) (2539324551/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4368304289/2500000000) (3904323017/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11264927343/10000000000) (-9859812569/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (2926715463/1250000000) (12448699081/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2435631563/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1843204681/2500000000) := isub (2435631563/10000000000) (1843204681/2500000000) (isub (1093321189/400000000) (7696635607/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5865341511/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2435631563/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (9/16) (33/40) (2983539/8388608) (5865341511/10000000000) (2435631563/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (121/160) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  rcases le_total t (253/320) with g1 | g1
  · 
    rcases le_total σ (17/32) with g2 | g2
    · 
      rcases le_total t (99/128) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (17/32) with g4 | g4
    · 
      rcases le_total t (517/640) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        rcases le_total σ (33/64) with g6 | g6
        · 
          exact bx4 σ t h1 g6 g5 h4
        · 
          exact bx5 σ t g6 g4 g5 h4
    · 
      exact bx6 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (121/160) ≤ |s.im| → |s.im| ≤ (33/40) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c10
end EM

#print axioms EM.RB_T110_c10.zeta_ne_zero_rect
