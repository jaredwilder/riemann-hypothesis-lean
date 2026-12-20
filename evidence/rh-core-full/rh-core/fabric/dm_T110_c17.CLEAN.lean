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

namespace RB_T110_c17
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

theorem pt0 : ((8123891613/10000000000) ≤ Real.cos (1275/2048) ∧ Real.cos (1275/2048) ≤ (4061945807/5000000000)) ∧ ((5831156407/10000000000) ≤ Real.sin (1275/2048) ∧ Real.sin (1275/2048) ≤ (728894551/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2756743213/5000000000) ≤ Real.cos (2021/2048) ∧ Real.cos (2021/2048) ≤ (5513486427/10000000000)) ∧ ((521421837/625000000) ≤ Real.sin (2021/2048) ∧ Real.sin (2021/2048) ≤ (8342749393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((319952299/1000000000) ≤ Real.cos (1275/1024) ∧ Real.cos (1275/1024) ≤ (3199522991/10000000000)) ∧ ((9474336527/10000000000) ≤ Real.sin (1275/1024) ∧ Real.sin (1275/1024) ≤ (592146033/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((250309541/2000000000) ≤ Real.cos (185/128) ∧ Real.cos (185/128) ≤ (625773853/5000000000)) ∧ ((9921372301/10000000000) ≤ Real.sin (185/128) ∧ Real.sin (185/128) ≤ (4960686151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-380811819/10000000000) ≤ Real.cos (3295/2048) ∧ Real.cos (3295/2048) ≤ (-190405909/5000000000)) ∧ ((9992746487/10000000000) ≤ Real.sin (3295/2048) ∧ Real.sin (3295/2048) ≤ (1249093311/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((8089585421/10000000000) ≤ Real.cos (1287/2048) ∧ Real.cos (1287/2048) ≤ (4044792711/5000000000)) ∧ ((1469664241/2500000000) ≤ Real.sin (1287/2048) ∧ Real.sin (1287/2048) ≤ (1175731393/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((5435851713/10000000000) ≤ Real.cos (255/256) ∧ Real.cos (255/256) ≤ (2717925857/5000000000)) ∧ ((8393540143/10000000000) ≤ Real.sin (255/256) ∧ Real.sin (255/256) ≤ (524596259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((1544139229/5000000000) ≤ Real.cos (1287/1024) ∧ Real.cos (1287/1024) ≤ (3088278459/10000000000)) ∧ ((1902235907/2000000000) ≤ Real.sin (1287/1024) ∧ Real.sin (1287/1024) ≤ (594448721/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((1115791201/10000000000) ≤ Real.cos (747/512) ∧ Real.cos (747/512) ≤ (557895601/5000000000)) ∧ ((4968777767/5000000000) ≤ Real.sin (747/512) ∧ Real.sin (747/512) ≤ (1987511107/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-107379129/2000000000) ≤ Real.cos (3327/2048) ∧ Real.cos (3327/2048) ≤ (-134223911/2500000000)) ∧ ((9985576751/10000000000) ≤ Real.sin (3327/2048) ∧ Real.sin (3327/2048) ≤ (624098547/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((2026693327/2500000000) ≤ Real.cos (1281/2048) ∧ Real.cos (1281/2048) ≤ (8106773309/10000000000)) ∧ ((1463732953/2500000000) ≤ Real.sin (1281/2048) ∧ Real.sin (1281/2048) ≤ (5854931813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((5476770833/10000000000) ≤ Real.cos (1015/1024) ∧ Real.cos (1015/1024) ≤ (2738385417/5000000000)) ∧ ((4183448973/5000000000) ≤ Real.sin (1015/1024) ∧ Real.sin (1015/1024) ≤ (8366897947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((3143954693/10000000000) ≤ Real.cos (1281/1024) ∧ Real.cos (1281/1024) ≤ (1571977347/5000000000)) ∧ ((9492920987/10000000000) ≤ Real.sin (1281/1024) ∧ Real.sin (1281/1024) ≤ (2373230247/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((118369711/1000000000) ≤ Real.cos (1487/1024) ∧ Real.cos (1487/1024) ≤ (1183697111/10000000000)) ∧ ((2482423981/2500000000) ≤ Real.sin (1487/1024) ∧ Real.sin (1487/1024) ≤ (397187837/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((-57358467/1250000000) ≤ Real.cos (3311/2048) ∧ Real.cos (3311/2048) ≤ (-91773547/2000000000)) ∧ ((1248683309/1250000000) ≤ Real.sin (3311/2048) ∧ Real.sin (3311/2048) ≤ (9989466473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((1006875187/1250000000) ≤ Real.cos (1299/2048) ∧ Real.cos (1299/2048) ≤ (8055001497/10000000000)) ∧ ((2962977847/5000000000) ≤ Real.sin (1299/2048) ∧ Real.sin (1299/2048) ≤ (1185191139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1071549829/2000000000) ≤ Real.cos (2059/2048) ∧ Real.cos (2059/2048) ≤ (2678874573/5000000000)) ∧ ((337744339/400000000) ≤ Real.sin (2059/2048) ∧ Real.sin (2059/2048) ≤ (2110902119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((2976609821/10000000000) ≤ Real.cos (1299/1024) ∧ Real.cos (1299/1024) ≤ (1488304911/5000000000)) ∧ ((9546716397/10000000000) ≤ Real.sin (1299/1024) ∧ Real.sin (1299/1024) ≤ (4773358199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((974966703/10000000000) ≤ Real.cos (3017/2048) ∧ Real.cos (3017/2048) ≤ (60935419/625000000)) ∧ ((995235851/1000000000) ≤ Real.sin (3017/2048) ∧ Real.sin (3017/2048) ≤ (9952358511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-343988617/5000000000) ≤ Real.cos (1679/1024) ∧ Real.cos (1679/1024) ≤ (-687977233/10000000000)) ∧ ((1247038287/1250000000) ≤ Real.sin (1679/1024) ∧ Real.sin (1679/1024) ≤ (9976306297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-52106513/250000000) ≤ Real.cos (3647/2048) ∧ Real.cos (3647/2048) ≤ (-2084260519/10000000000)) ∧ ((1956076257/2000000000) ≤ Real.sin (3647/2048) ∧ Real.sin (3647/2048) ≤ (4890190643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((320805641/400000000) ≤ Real.cos (1311/2048) ∧ Real.cos (1311/2048) ≤ (4010070513/5000000000)) ∧ ((5973050973/10000000000) ≤ Real.sin (1311/2048) ∧ Real.sin (1311/2048) ≤ (2986525487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((2637518933/5000000000) ≤ Real.cos (2079/2048) ∧ Real.cos (2079/2048) ≤ (5275037867/10000000000)) ∧ ((8495526793/10000000000) ≤ Real.sin (2079/2048) ∧ Real.sin (2079/2048) ≤ (4247763397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((1429926939/5000000000) ≤ Real.cos (2623/2048) ∧ Real.cos (2623/2048) ≤ (2859853879/10000000000)) ∧ ((4791169893/5000000000) ≤ Real.sin (2623/2048) ∧ Real.sin (2623/2048) ≤ (9582339787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((838812421/10000000000) ≤ Real.cos (3045/2048) ∧ Real.cos (3045/2048) ≤ (419406211/5000000000)) ∧ ((622797349/625000000) ≤ Real.sin (3045/2048) ∧ Real.sin (3045/2048) ≤ (1992951517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-562773303/2500000000) ≤ Real.cos (1841/1024) ∧ Real.cos (1841/1024) ≤ (-2251093211/10000000000)) ∧ ((2435833781/2500000000) ≤ Real.sin (1841/1024) ∧ Real.sin (1841/1024) ≤ (77946681/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((4018802877/5000000000) ≤ Real.cos (1305/2048) ∧ Real.cos (1305/2048) ≤ (1607521151/2000000000)) ∧ ((2974764433/5000000000) ≤ Real.sin (1305/2048) ∧ Real.sin (1305/2048) ≤ (5949528867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((5316456883/10000000000) ≤ Real.cos (2069/2048) ∧ Real.cos (2069/2048) ≤ (1329114221/2500000000)) ∧ ((42348343/50000000) ≤ Real.sin (2069/2048) ∧ Real.sin (2069/2048) ≤ (8469668601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((2915950987/10000000000) ≤ Real.cos (2611/2048) ∧ Real.cos (2611/2048) ≤ (728987747/2500000000)) ∧ ((1913083687/2000000000) ≤ Real.sin (2611/2048) ∧ Real.sin (2611/2048) ≤ (2391354609/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((28340961/312500000) ≤ Real.cos (3031/2048) ∧ Real.cos (3031/2048) ≤ (906910753/10000000000)) ∧ ((4979395367/5000000000) ≤ Real.sin (3031/2048) ∧ Real.sin (3031/2048) ≤ (1991758147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-765895339/10000000000) ≤ Real.cos (1687/1024) ∧ Real.cos (1687/1024) ≤ (-382947669/5000000000)) ∧ ((4985313539/5000000000) ≤ Real.sin (1687/1024) ∧ Real.sin (1687/1024) ≤ (9970627079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-28751329/156250000) ≤ Real.cos (899/512) ∧ Real.cos (899/512) ≤ (-368017011/2000000000)) ∧ ((9829246511/10000000000) ≤ Real.sin (899/512) ∧ Real.sin (899/512) ≤ (614327907/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (143/160) ≤ t) (h4 : t ≤ (231/256)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (143/160) ≤ t ∧ t ≤ (231/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (649593/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (656007/1048576) := imul_nn (649593/1048576) (656007/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1275/2048) (3207/1048576) (by norm_num) hx2
  have hc2 : (2026504853/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8141725819/10000000000) := cos_encl2 _ (1275/2048) (isub (2026504853/2500000000) (8141725819/10000000000) (imul_nn (8123853617/10000000000) (4061945807/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3566841/2000000000) (3566841/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5806282751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5856002791/10000000000) := sin_encl2 _ (1275/2048) (iadd (5806282751/10000000000) (5856002791/10000000000) (imul_nn (2915564567/5000000000) (728894551/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24846383/10000000000) (24846383/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5670077189/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1151414179/2000000000) := imul_nn (5670077189/10000000000) (1151414179/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4061435053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4140820261/10000000000) := imul_nn (4061435053/10000000000) (4140820261/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15670077189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3151414179/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4061435053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4140820261/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (257395/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (259981/262144) := imul_nn (257395/262144) (259981/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2021/2048) (1293/262144) (by norm_num) hx3
  have hc3 : (5472269551/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2777318117/5000000000) := cos_encl2 _ (2021/2048) (isub (5472269551/10000000000) (2777318117/5000000000) (imul_nn (2756709679/5000000000) (5513486427/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-41149807/10000000000) (41149807/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8315453167/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4184972067/5000000000) := sin_encl2 _ (2021/2048) (iadd (8315453167/10000000000) (4184972067/5000000000) (imul_nn (2085661977/2500000000) (8342749393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-27194741/10000000000) (27194741/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3105644391/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3206971661/10000000000) := imul_nn (3105644391/10000000000) (3206971661/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (7550751/16000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4832390909/10000000000) := imul_nn (7550751/16000000) (4832390909/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (938786079/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4741010639/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2195163607/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (897321117/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (649593/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (656007/524288) := imul_nn (649593/524288) (656007/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1275/1024) (3207/524288) (by norm_num) hx4
  have hc4 : (25132079/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3257476249/10000000000) := cos_encl2 _ (1275/1024) (isub (25132079/80000000) (3257476249/10000000000) (imul_nn (3199463133/10000000000) (3199522991/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-28976629/5000000000) (28976629/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9454588223/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1898781517/2000000000) := sin_encl2 _ (1275/1024) (iadd (9454588223/10000000000) (1898781517/2000000000) (imul_nn (118426991/125000000) (592146033/625000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19571057/10000000000) (19571057/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1537096443/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1628738513/10000000000) := imul_nn (1537096443/10000000000) (1628738513/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2312998289/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (189878197/400000000) := imul_nn (2312998289/5000000000) (189878197/400000000) hp4 hs4 (by norm_num)
  have hS4 : (20312818023/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20592781069/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6703325503/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2744033219/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (377057/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (380703/262144) := imul_nn (377057/262144) (380703/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (185/128) (1823/262144) (by norm_num) hx5
  have hc5 : (1182522303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (264108569/2000000000) := cos_encl2 _ (185/128) (isub (1182522303/10000000000) (264108569/2000000000) (imul_nn (625758721/5000000000) (625773853/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-68995139/10000000000) (68995139/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9912428893/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9930075807/10000000000) := sin_encl2 _ (185/128) (iadd (9912428893/10000000000) (9930075807/10000000000) (imul_nn (4960566199/5000000000) (4960686151/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1740701/2000000000) (1740701/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (515706723/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (590564943/10000000000) := imul_nn (515706723/10000000000) (590564943/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4322883563/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1110216657/2500000000) := imul_nn (4322883563/10000000000) (1110216657/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (10414262373/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5295836503/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17729534569/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18161032723/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (209845/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (211915/131072) := imul_nn (209845/131072) (211915/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3295/2048) (1035/131072) (by norm_num) hx6
  have hc6 : (-57464847/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-75473247/2500000000) := cos_encl2 _ (3295/2048) (isub (-57464847/1250000000) (-75473247/2500000000) (imul_py (-380811819/10000000000) (-76159989/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-78906957/10000000000) (78906957/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9989427893/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (499787677/500000000) := sin_encl2 _ (3295/2048) (iadd (9989427893/10000000000) (499787677/500000000) (imul_nn (1998486989/2000000000) (1249093311/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-751763/2500000000) (751763/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-187679467/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-59922323/5000000000) := imul_px (-187679467/10000000000) (-59922323/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (991393893/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (816150127/2000000000) := imul_nn (991393893/2500000000) (816150127/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (20640845279/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10531750683/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21695110141/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11120891679/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10531750683/10000000000) (-1249738679/1250000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1211875293/625000000) (10034867101/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-563038401/5000000000) (-179766969/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7732177203/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4676378447/5000000000) := iadd (7732177203/10000000000) (4676378447/5000000000) (iadd (1771650801/2000000000) (1007182477/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4611938867/2500000000) (19006518811/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-11120891679/10000000000) (-5254284487/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2974181679/1250000000) (2448450381/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (558977579/1250000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3166978529/5000000000) := isub (558977579/1250000000) (3166978529/5000000000) (isub (14478162221/5000000000) (3012741049/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7732177203/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (558977579/1250000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (231/256) (856159/2097152) (7732177203/10000000000) (558977579/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (231/256) ≤ t) (h4 : t ≤ (583/640)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (231/256) ≤ t ∧ t ≤ (583/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (327901/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (331043/524288) := imul_nn (327901/524288) (331043/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1287/2048) (1571/524288) (by norm_num) hx2
  have hc2 : (8071934033/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8107200493/10000000000) := cos_encl2 _ (1287/2048) (isub (8071934033/10000000000) (8107200493/10000000000) (imul_nn (505596819/625000000) (4044792711/5000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-17615071/10000000000) (17615071/10000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (365899411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5902896961/10000000000) := sin_encl2 _ (1287/2048) (iadd (365899411/625000000) (5902896961/10000000000) (imul_nn (1469657643/2500000000) (1175731393/2000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-6059999/2500000000) (6059999/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5646234817/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5732657797/10000000000) := imul_nn (5646234817/10000000000) (5732657797/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2047542991/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2086989727/5000000000) := imul_nn (2047542991/5000000000) (2086989727/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15646234817/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15732657797/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2047542991/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2086989727/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (129935/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (131185/131072) := imul_nn (129935/131072) (131185/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (255/256) (625/131072) (by norm_num) hx3
  have hc3 : (1079153279/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5475875233/10000000000) := cos_encl2 _ (255/256) (isub (1079153279/2000000000) (5475875233/10000000000) (imul_nn (2717894957/5000000000) (2717925857/5000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-40023519/10000000000) (40023519/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4183762279/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1683892061/2000000000) := sin_encl2 _ (255/256) (iadd (4183762279/5000000000) (1683892061/2000000000) (imul_nn (8393444719/10000000000) (524596259/625000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-25920161/10000000000) (25920161/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3062227013/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3161498963/10000000000) := imul_nn (3062227013/10000000000) (3161498963/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (237438557/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1215244773/2500000000) := imul_nn (237438557/500000000) (1215244773/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1870846183/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (472353919/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4421928561/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4517479273/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1311605/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1324171/1048576) := imul_nn (1311605/1048576) (1324171/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1287/1024) (6283/1048576) (by norm_num) hx4
  have hc4 : (3031232641/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (786317209/2500000000) := cos_encl2 _ (1287/1024) (isub (3031232641/10000000000) (786317209/2500000000) (imul_nn (1544111509/5000000000) (3088278459/10000000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-56990377/10000000000) (56990377/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4746252013/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9529684303/10000000000) := sin_encl2 _ (1287/1024) (iadd (4746252013/5000000000) (9529684303/10000000000) (imul_nn (9511008793/10000000000) (594448721/625000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-18504767/10000000000) (18504767/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1483139349/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1572634793/10000000000) := imul_nn (1483139349/10000000000) (1572634793/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (928909649/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (595605411/1250000000) := imul_nn (928909649/2000000000) (595605411/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (20191601179/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20466791553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13488405367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6899900917/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1522397/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1537315/1048576) := imul_nn (1522397/1048576) (1537315/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (747/512) (7459/1048576) (by norm_num) hx5
  have hc5 : (522536299/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (593240787/5000000000) := cos_encl2 _ (747/512) (isub (522536299/5000000000) (593240787/5000000000) (imul_nn (111576297/1000000000) (557895601/5000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-17672593/2500000000) (17672593/2500000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4964683487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2486373167/2500000000) := sin_encl2 _ (747/512) (iadd (4964683487/5000000000) (2486373167/2500000000) (imul_nn (9937304107/10000000000) (1987511107/2000000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-7937133/10000000000) (7937133/10000000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (45576389/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (530610897/10000000000) := imul_nn (45576389/1000000000) (530610897/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (866054077/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4447761261/10000000000) := imul_nn (866054077/2000000000) (4447761261/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (20647365069/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (419948049/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2227334469/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3649512619/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1695319/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1711529/1048576) := imul_nn (1695319/1048576) (1711529/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3327/2048) (8105/1048576) (by norm_num) hx6
  have hc6 : (-76759933/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-229847893/5000000000) := cos_encl2 _ (3327/2048) (isub (-76759933/1250000000) (-229847893/5000000000) (imul_py (-107379129/2000000000) (-107375921/2000000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-77183819/10000000000) (77183819/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9981128501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (624357919/625000000) := sin_encl2 _ (3327/2048) (iadd (9981128501/10000000000) (624357919/625000000) (imul_nn (9985278453/10000000000) (624098547/625000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-64843/156250000) (64843/156250000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-125348487/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-182488767/10000000000) := imul_px (-125348487/5000000000) (-182488767/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1981140451/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4078290189/10000000000) := imul_nn (1981140451/5000000000) (4078290189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4079333619/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20814913683/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10890478327/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5581463321/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5203728421/5000000000) (-2469909027/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (3930782021/2000000000) (1271091061/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-376045461/2500000000) (-547466301/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7742271419/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4681444133/5000000000) := iadd (7742271419/10000000000) (4681444133/5000000000) (iadd (9246453263/10000000000) (2614455217/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2300600747/1250000000) (9480542717/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-5581463321/5000000000) (-10550150879/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (5943421353/2500000000) (12234870567/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4485215721/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (793790833/1250000000) := isub (4485215721/10000000000) (793790833/1250000000) (isub (5790991371/2000000000) (7531003019/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7742271419/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4485215721/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (583/640) (856159/2097152) (7742271419/10000000000) (4485215721/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (143/160) ≤ t) (h4 : t ≤ (583/640)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (143/160) ≤ t ∧ t ≤ (583/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (649593/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (662151/1048576) := imul_nn (649593/1048576) (662151/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1281/2048) (6279/1048576) (by norm_num) hx2
  have hc2 : (4035783961/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (162836667/200000000) := cos_encl2 _ (1281/2048) (isub (4035783961/5000000000) (162836667/200000000) (imul_nn (8106627963/10000000000) (8106773309/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-35060041/10000000000) (35060041/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2322513/4000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5903476153/10000000000) := sin_encl2 _ (1281/2048) (iadd (2322513/4000000) (5903476153/10000000000) (imul_nn (146370671/250000000) (5854931813/10000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-2427217/500000000) (2427217/500000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2792580049/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2847565549/5000000000) := imul_nn (2792580049/5000000000) (2847565549/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1004421249/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2064711299/5000000000) := imul_nn (1004421249/2500000000) (2064711299/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7792580049/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7847565549/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1004421249/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2064711299/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (1029339/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1049381/1048576) := imul_nn (1029339/1048576) (1049381/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1015/1024) (10021/1048576) (by norm_num) hx3
  have hc3 : (337285013/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5556731357/10000000000) := cos_encl2 _ (1015/1024) (isub (337285013/625000000) (5556731357/10000000000) (imul_nn (5476520731/10000000000) (2738385417/5000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-79960523/10000000000) (79960523/10000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4157087811/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2104809547/2500000000) := sin_encl2 _ (1015/1024) (iadd (4157087811/5000000000) (2104809547/2500000000) (imul_nn (8366515863/10000000000) (8366897947/10000000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-52340241/10000000000) (52340241/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3010552831/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (394197519/1250000000) := imul_nn (3010552831/10000000000) (394197519/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (463818877/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4778122377/10000000000) := imul_nn (463818877/1000000000) (4778122377/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18595712929/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15078969/8000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4327936883/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (356301799/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (649593/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (662151/524288) := imul_nn (649593/524288) (662151/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1281/1024) (6279/524288) (by norm_num) hx4
  have hc4 : (3030039703/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1628822107/5000000000) := cos_encl2 _ (1281/1024) (isub (3030039703/10000000000) (1628822107/5000000000) (imul_nn (3143729223/10000000000) (1571977347/5000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-1421119/125000000) (1421119/125000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9454587437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9530573751/10000000000) := sin_encl2 _ (1281/1024) (iadd (9454587437/10000000000) (9530573751/10000000000) (imul_nn (47461201/50000000) (2373230247/2500000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-37652763/10000000000) (37652763/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1450787521/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (398480077/2500000000) := imul_nn (1450787521/10000000000) (398480077/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4526870541/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (932635613/2000000000) := imul_nn (4526870541/10000000000) (932635613/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (400930009/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10221315779/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13182744307/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (84817019/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1508061/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1537315/1048576) := imul_nn (1508061/1048576) (1537315/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1487/1024) (14627/1048576) (by norm_num) hx5
  have hc5 : (10450687/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (264442071/2000000000) := cos_encl2 _ (1487/1024) (isub (10450687/100000000) (264442071/2000000000) (imul_nn (147947743/1250000000) (1183697111/10000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-34628311/2500000000) (34628311/2500000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4956108989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9946207783/10000000000) := sin_encl2 _ (1487/1024) (iadd (4956108989/5000000000) (9946207783/10000000000) (imul_nn (2482182459/2500000000) (397187837/400000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-8255929/5000000000) (8255929/5000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (2222219/50000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (576626111/10000000000) := imul_nn (2222219/50000000) (576626111/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2107719727/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (542202219/1250000000) := imul_nn (2107719727/5000000000) (542202219/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (81963777/40000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21019257669/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17398183761/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2238542599/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (839499/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (855733/524288) := imul_nn (839499/524288) (855733/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3311/2048) (8117/524288) (by norm_num) hx6
  have hc6 : (-122704829/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-76039083/2500000000) := cos_encl2 _ (3311/2048) (isub (-122704829/2000000000) (-76039083/2500000000) (imul_py (-57358467/1250000000) (-458812741/10000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-154656409/10000000000) (154656409/10000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9981165113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (124957133/125000000) := sin_encl2 _ (3311/2048) (iadd (9981165113/10000000000) (124957133/125000000) (imul_nn (62426683/62500000) (9989466473/10000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-7104167/10000000000) (7104167/10000000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-243555309/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-117409667/10000000000) := imul_px (-243555309/10000000000) (-117409667/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3852904417/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (198420703/500000000) := imul_nn (3852904417/10000000000) (198420703/500000000) hp6 hs6 (by norm_num)
  have hS6 : (20247388941/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10450924001/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10625544089/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5469188713/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5062166313/5000000000) (-4745481783/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18993160059/10000000000) (19928356373/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-730665927/5000000000) (-352229001/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7407495579/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1946586961/2000000000) := iadd (7407495579/10000000000) (1946586961/2000000000) (iadd (8868827433/10000000000) (10437392807/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9048051933/5000000000) (3808055433/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2649138283/2500000000) (-9961447583/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11558713251/5000000000) (595262109/250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4247067089/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1303880759/2000000000) := isub (4247067089/10000000000) (1303880759/2000000000) (isub (28057551449/10000000000) (29636830297/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7407495579/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4247067089/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (583/640) (3330089/8388608) (7407495579/10000000000) (4247067089/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (583/640) ≤ t) (h4 : t ≤ (1177/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (583/640) ≤ t ∧ t ≤ (1177/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (165461/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (167083/262144) := imul_nn (165461/262144) (167083/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1299/2048) (811/262144) (by norm_num) hx2
  have hc2 : (8036629703/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4036667371/5000000000) := cos_encl2 _ (1299/2048) (isub (8036629703/10000000000) (4036667371/5000000000) (imul_nn (2013740737/2500000000) (8055001497/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-3666649/2000000000) (3666649/2000000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5901007419/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5950875611/10000000000) := sin_encl2 _ (1299/2048) (iadd (5901007419/10000000000) (5950875611/10000000000) (imul_nn (1185185467/2000000000) (1185191139/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-6229979/2500000000) (6229979/2500000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2810769901/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5708711089/10000000000) := imul_nn (2810769901/5000000000) (5708711089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (128990437/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4207905491/10000000000) := imul_nn (128990437/312500000) (4207905491/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7810769901/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15708711089/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (128990437/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4207905491/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1049135/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1059281/1048576) := imul_nn (1049135/1048576) (1059281/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2059/2048) (5073/1048576) (by norm_num) hx3
  have hc3 : (106336727/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699299619/5000000000) := cos_encl2 _ (2059/2048) (isub (106336727/200000000) (2699299619/5000000000) (imul_nn (2678843221/5000000000) (2678874573/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-10212523/2500000000) (10212523/2500000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4208794461/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2117382303/2500000000) := sin_encl2 _ (2059/2048) (iadd (4208794461/5000000000) (2117382303/2500000000) (imul_nn (4221754829/5000000000) (2110902119/2500000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-810023/312500000) (810023/312500000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3017432317/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3116883633/10000000000) := imul_nn (3017432317/10000000000) (3116883633/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4777183869/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2444943199/5000000000) := imul_nn (4777183869/10000000000) (2444943199/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18638972119/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9412797361/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8904877853/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9097791889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1323689/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1336663/1048576) := imul_nn (1323689/1048576) (1336663/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1299/1024) (6487/1048576) (by norm_num) hx4
  have hc4 : (1458746119/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3035670443/10000000000) := cos_encl2 _ (1299/1024) (isub (1458746119/5000000000) (3035670443/10000000000) (imul_nn (2976552859/10000000000) (1488304911/5000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-59060621/10000000000) (59060621/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1905623791/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9565131151/10000000000) := sin_encl2 _ (1299/1024) (iadd (1905623791/2000000000) (9565131151/10000000000) (imul_nn (2386633427/2500000000) (4773358199/5000000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-18414753/10000000000) (18414753/10000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (57099511/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (23716181/156250000) := imul_nn (57099511/400000000) (23716181/156250000) hp4 hc4 (by norm_num)
  have hi4 : (4661974127/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1195641679/2500000000) := imul_nn (4661974127/10000000000) (1195641679/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (10033229947/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10171715153/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (678342599/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2776071721/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (768657/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (776047/524288) := imul_nn (768657/524288) (776047/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3017/2048) (3695/524288) (by norm_num) hx5
  have hc5 : (904801717/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (261276869/2500000000) := cos_encl2 _ (3017/2048) (isub (904801717/10000000000) (261276869/2500000000) (imul_nn (974942489/10000000000) (60935419/625000000) pt38.1 hd5.1 (by norm_num)) (imul_px (-17535193/2500000000) (17535193/2500000000) pt38.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4972620059/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9959229739/10000000000) := sin_encl2 _ (3017/2048) (iadd (4972620059/5000000000) (9959229739/10000000000) (imul_nn (4976055673/5000000000) (9952358511/10000000000) pt38.2 hd5.1 (by norm_num)) (imul_px (-1717807/2500000000) (1717807/2500000000) pt38.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (394590721/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (233693227/5000000000) := imul_nn (394590721/10000000000) (233693227/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4337192781/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1113476167/2500000000) := imul_nn (4337192781/10000000000) (1113476167/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4092210123/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (520270419/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17904044761/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18334263273/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (427745/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (431903/262144) := imul_nn (427745/262144) (431903/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1679/1024) (2079/262144) (by norm_num) hx6
  have hc6 : (-383548441/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-608835949/10000000000) := cos_encl2 _ (1679/1024) (isub (-383548441/5000000000) (-608835949/10000000000) (imul_py (-343988617/5000000000) (-687955597/10000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-2472489/312500000) (2472489/312500000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1246317047/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9981762477/10000000000) := sin_encl2 _ (1679/1024) (iadd (1246317047/1250000000) (9981762477/10000000000) (imul_nn (2493998139/2500000000) (9976306297/10000000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-272809/500000000) (272809/500000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-156583047/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-120847009/5000000000) := imul_px (-156583047/5000000000) (-120847009/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3958076069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2037519403/5000000000) := imul_nn (3958076069/10000000000) (2037519403/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (20147884521/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10284561371/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2186212083/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22409302079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (464571/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (469061/262144) := imul_nn (464571/262144) (469061/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3647/2048) (2245/262144) (by norm_num) hx7
  have hc7 : (-108400983/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2000424947/10000000000) := cos_encl2 _ (3647/2048) (isub (-108400983/500000000) (-2000424947/10000000000) (imul_py (-52106513/250000000) (-2084184087/10000000000) pt40.1 hd7.1 (by norm_num)) (imul_px (-4187957/500000000) (4187957/500000000) pt40.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (976217303/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2449557721/2500000000) := sin_encl2 _ (3647/2048) (iadd (976217303/1000000000) (2449557721/2500000000) (imul_nn (2445005657/2500000000) (4890190643/5000000000) pt40.2 hd7.1 (by norm_num)) (imul_nx (-8924799/5000000000) (8924799/5000000000) pt40.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-409717359/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-733446477/10000000000) := imul_px (-409717359/5000000000) (-733446477/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (894813803/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (925846143/2500000000) := imul_nn (894813803/2500000000) (925846143/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (19328449803/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3967135253/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12720688021/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26112686651/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9917838133/10000000000) (-9362217873/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (181058621/78125000) (12005715699/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2868021513/5000000000) (-5134125339/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7521622329/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4757544093/5000000000) := iadd (7521622329/10000000000) (4757544093/5000000000) (iadd (2651533071/2000000000) (585968541/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8803504871/5000000000) (18239524191/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6528171663/5000000000) (-308079163/250000000) hM hI7 (by norm_num)
  have f3 := icmul (6263696621/2500000000) (6480923001/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2003242129/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6241081033/10000000000) := isub (2003242129/5000000000) (6241081033/10000000000) (isub (14965088131/5000000000) (31295867517/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7521622329/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2003242129/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (1177/1280) (3170597/8388608) (7521622329/10000000000) (2003242129/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1177/1280) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1177/1280) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (333943/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (337289/524288) := imul_nn (333943/524288) (337289/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1311/2048) (1673/524288) (by norm_num) hx2
  have hc2 : (400052011/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4019600499/5000000000) := cos_encl2 _ (1311/2048) (isub (400052011/500000000) (4019600499/5000000000) (imul_nn (250628131/312500000) (4010070513/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-4764993/2500000000) (4764993/2500000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2973714169/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2999321599/5000000000) := sin_encl2 _ (1311/2048) (iadd (2973714169/5000000000) (2999321599/5000000000) (imul_nn (2986510281/5000000000) (2986525487/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-799757/312500000) (799757/312500000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1399161331/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2842287441/5000000000) := imul_nn (1399161331/2500000000) (2842287441/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4160164939/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1060420571/2500000000) := imul_nn (4160164939/10000000000) (1060420571/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3899161331/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7842287441/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4160164939/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1060420571/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (66205/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (66851/65536) := imul_nn (66205/65536) (66851/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2079/2048) (323/65536) (by norm_num) hx3
  have hc3 : (5233102839/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2658454413/5000000000) := cos_encl2 _ (2079/2048) (isub (5233102839/10000000000) (2658454413/5000000000) (imul_nn (2637486899/5000000000) (5275037867/10000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-41870959/10000000000) (41870959/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8469425117/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8521525287/10000000000) := sin_encl2 _ (2079/2048) (iadd (8469425117/10000000000) (8521525287/10000000000) (imul_nn (849542361/1000000000) (4247763397/5000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-25998493/10000000000) (25998493/10000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1484955769/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1534859819/5000000000) := imul_nn (1484955769/5000000000) (1534859819/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2403301077/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2459953177/5000000000) := imul_nn (2403301077/5000000000) (2459953177/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9283278431/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (468857363/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8966767093/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4580794319/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (668331/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (674645/524288) := imul_nn (668331/524288) (674645/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2623/2048) (3157/524288) (by norm_num) hx4
  have hc4 : (112084079/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (583510787/2000000000) := cos_encl2 _ (2623/2048) (isub (112084079/400000000) (583510787/2000000000) (imul_nn (2859802031/10000000000) (2859853879/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-7212507/1250000000) (7212507/1250000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1912989091/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9599560397/10000000000) := sin_encl2 _ (2623/2048) (iadd (1912989091/2000000000) (9599560397/10000000000) (imul_nn (1916433213/2000000000) (9582339787/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-1722061/1000000000) (1722061/1000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (342757237/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (364694329/2500000000) := imul_nn (342757237/2500000000) (364694329/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2339996407/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4799781343/10000000000) := imul_nn (2339996407/5000000000) (4799781343/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1993758581/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5053267959/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13646759907/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13961369981/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1551759/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1566321/1048576) := imul_nn (1551759/1048576) (1566321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3045/2048) (7281/1048576) (by norm_num) hx5
  have hc5 : (192399971/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (908004737/10000000000) := cos_encl2 _ (3045/2048) (isub (192399971/2500000000) (908004737/10000000000) (imul_nn (838792199/10000000000) (419406211/5000000000) pt46.1 hd5.1 (by norm_num)) (imul_px (-13838463/2000000000) (13838463/2000000000) pt46.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9958692893/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (199411641/200000000) := sin_encl2 _ (3045/2048) (iadd (9958692893/10000000000) (199411641/200000000) (imul_nn (4982258679/5000000000) (1992951517/2000000000) pt46.2 hd5.1 (by norm_num)) (imul_px (-1164893/2000000000) (1164893/2000000000) pt46.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (167814101/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (406072221/10000000000) := imul_nn (167814101/5000000000) (406072221/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (868611927/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2229490789/5000000000) := imul_nn (868611927/2000000000) (2229490789/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (5068303503/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20619144057/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8994909771/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18420351559/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (863801/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (871879/524288) := imul_nn (863801/524288) (871879/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1695/1024) (4039/524288) (by norm_num) hx6
  have hc6 : (-230132447/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-95872321/1250000000) := cos_encl2 _ (1695/1024) (isub (-230132447/2500000000) (-95872321/1250000000) (imul_py (-421883349/5000000000) (-421870829/5000000000) pt47.1 hd6.1 (by norm_num)) (imul_px (-7676309/1000000000) (7676309/1000000000) pt47.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (398301737/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4985419749/5000000000) := sin_encl2 _ (1695/1024) (iadd (398301737/400000000) (4985419749/5000000000) (imul_nn (9964043619/10000000000) (1245542413/1250000000) pt47.2 hd6.1 (by norm_num)) (imul_nx (-3250097/5000000000) (3250097/5000000000) pt47.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-93951209/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-304473039/10000000000) := imul_px (-93951209/2500000000) (-304473039/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3952918163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4070579517/10000000000) := imul_nn (3952918163/10000000000) (4070579517/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2487176147/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10157335509/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4388547541/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5622732769/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (1876243/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1894125/1048576) := imul_nn (1876243/1048576) (1894125/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1841/1024) (8941/1048576) (by norm_num) hx7
  have hc7 : (-2334172703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-433586377/2000000000) := cos_encl2 _ (1841/1024) (isub (-2334172703/10000000000) (-433586377/2000000000) (imul_py (-562773303/2500000000) (-140688211/625000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-83079491/10000000000) (83079491/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1944757259/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1220316219/1250000000) := sin_encl2 _ (1841/1024) (iadd (1944757259/2000000000) (1220316219/1250000000) (imul_nn (4871490461/5000000000) (77946681/80000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-19194627/10000000000) (19194627/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-882234689/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-397431057/5000000000) := imul_px (-882234689/10000000000) (-397431057/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1782590447/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (461236351/1250000000) := imul_nn (1782590447/5000000000) (461236351/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (19015174487/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2439976113/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25507918599/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6545205471/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2439976113/2500000000) (-4605237571/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (11727664137/5000000000) (1518692207/625000000) hT hI7 (by norm_num)
  have e3 := icmul (-6175642823/10000000000) (-2782017399/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7519780999/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (2381141343/2500000000) := iadd (7519780999/10000000000) (2381141343/2500000000) (iadd (6847711911/5000000000) (1508860017/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4371261791/2500000000) (226460283/125000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6545205471/5000000000) (-12355398071/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (12478133129/5000000000) (3228654457/1250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4011209579/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1562741831/2500000000) := isub (4011209579/10000000000) (1562741831/2500000000) (isub (5968089047/2000000000) (15603616791/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7519780999/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4011209579/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (297/320) (3170597/8388608) (7519780999/10000000000) (4011209579/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (583/640) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (583/640) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (330871/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (337289/524288) := imul_nn (330871/524288) (337289/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1305/2048) (3209/524288) (by norm_num) hx2
  have hc2 : (320041601/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (126156577/156250000) := cos_encl2 _ (1305/2048) (isub (320041601/400000000) (126156577/156250000) (imul_nn (4018727599/5000000000) (1607521151/2000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-36415173/10000000000) (36415173/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1475055449/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2999362247/5000000000) := sin_encl2 _ (1305/2048) (iadd (1475055449/2500000000) (2999362247/5000000000) (imul_nn (5949417423/10000000000) (5949528867/10000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-49195627/10000000000) (49195627/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2768178991/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2823848493/5000000000) := imul_nn (2768178991/5000000000) (2823848493/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2041343371/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4196047861/10000000000) := imul_nn (2041343371/5000000000) (4196047861/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7768178991/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7823848493/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2041343371/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4196047861/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (262345/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267319/262144) := imul_nn (262345/262144) (267319/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2069/2048) (2487/262144) (by norm_num) hx3
  have hc3 : (5235864591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5396809919/10000000000) := cos_encl2 _ (2069/2048) (isub (5235864591/10000000000) (5396809919/10000000000) (imul_nn (2658108813/5000000000) (1329114221/2500000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-16070607/2000000000) (16070607/2000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8418849403/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8520106637/10000000000) := sin_encl2 _ (2069/2048) (iadd (8418849403/10000000000) (8520106637/10000000000) (imul_nn (8469287439/10000000000) (8469668601/10000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-12609509/2500000000) (12609509/2500000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2920906347/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3062820847/10000000000) := imul_nn (2920906347/10000000000) (3062820847/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (146768207/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2417683837/5000000000) := imul_nn (146768207/312500000) (2417683837/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18457264329/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18710517833/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4389634683/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1806283107/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (662085/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (674747/524288) := imul_nn (662085/524288) (674747/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2611/2048) (6331/524288) (by norm_num) hx4
  have hc4 : (560046381/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515728737/5000000000) := cos_encl2 _ (2611/2048) (isub (560046381/2000000000) (1515728737/5000000000) (imul_nn (2915738391/10000000000) (728987747/2500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-57753243/5000000000) (57753243/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4764754847/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4800314891/5000000000) := sin_encl2 _ (2611/2048) (iadd (4764754847/5000000000) (4800314891/5000000000) (imul_nn (119559013/125000000) (2391354609/2500000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-17605673/5000000000) (17605673/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (268151041/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1483250261/10000000000) := imul_nn (268151041/2000000000) (1483250261/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4562743429/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2348727757/5000000000) := imul_nn (4562743429/10000000000) (2348727757/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9899009767/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10096884047/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2668402559/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13728871049/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (768657/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (783215/524288) := imul_nn (768657/524288) (783215/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3031/2048) (7279/524288) (by norm_num) hx5
  have hc5 : (768559571/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4082713/39062500) := cos_encl2 _ (3031/2048) (isub (768559571/10000000000) (4082713/39062500) (imul_nn (453411673/5000000000) (906910753/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-5530551/400000000) (5530551/400000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9945239757/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9971381913/10000000000) := sin_encl2 _ (3031/2048) (iadd (9945239757/10000000000) (9971381913/10000000000) (imul_nn (1991566187/2000000000) (1991758147/2000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-6295589/5000000000) (6295589/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (81712699/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (91161731/2000000000) := imul_nn (81712699/2500000000) (91161731/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4229482861/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (135893637/312500000) := imul_nn (4229482861/10000000000) (135893637/312500000) hp5 hs5 (by norm_num)
  have hS5 : (2012487033/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20649576749/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2196436957/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18077467433/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (855609/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (871879/524288) := imul_nn (855609/524288) (871879/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1687/1024) (8135/524288) (by norm_num) hx6
  have hc6 : (-115075299/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-76387011/1250000000) := cos_encl2 _ (1687/1024) (isub (-115075299/1250000000) (-76387011/1250000000) (imul_py (-765895339/10000000000) (-765803141/10000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-154707053/10000000000) (154707053/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (995754299/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9982510927/10000000000) := sin_encl2 _ (1687/1024) (iadd (995754299/1000000000) (9982510927/10000000000) (imul_nn (4984713419/5000000000) (9970627079/10000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-1485481/1250000000) (1485481/1250000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-365458477/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-29486723/1250000000) := imul_px (-365458477/10000000000) (-29486723/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (480473233/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (396283267/1000000000) := imul_nn (480473233/1250000000) (396283267/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (19759411853/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4082736593/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (267691019/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22040300103/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (464677/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (473563/262144) := imul_nn (464677/262144) (473563/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3665/2048) (4443/262144) (by norm_num) hx7
  have hc7 : (-1167793583/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-80175189/400000000) := cos_encl2 _ (3665/2048) (isub (-1167793583/5000000000) (-80175189/400000000) (imul_py (-1085069647/5000000000) (-2169827597/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-2585123/156250000) (2585123/156250000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9723501967/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (153101033/156250000) := sin_encl2 _ (3665/2048) (iadd (9723501967/10000000000) (153101033/156250000) (imul_nn (9760283007/10000000000) (610105317/625000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-459763/125000000) (459763/125000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-428166419/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-712888249/10000000000) := imul_px (-428166419/5000000000) (-712888249/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1729155959/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1796282411/5000000000) := imul_nn (1729155959/5000000000) (1796282411/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3780615803/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4925198679/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12436796719/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1025314597/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9542572441/10000000000) (-553801143/625000000) hM hS7 (by norm_num)
  have e2 := imul_nn (11329144511/5000000000) (23790502759/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2997164933/5000000000) (-4990217743/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1424277343/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1242433341/1250000000) := iadd (1424277343/2000000000) (1242433341/1250000000) (iadd (13115716581/10000000000) (14929684471/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (860976177/500000000) (571400003/312500000) hT hS7 (by norm_num)
  have f2 := imul_py (-12415918949/10000000000) (-2914874231/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (12104091713/5000000000) (12573976877/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (373106671/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6492535619/10000000000) := isub (373106671/1000000000) (6492535619/10000000000) (isub (1804938779/625000000) (6140143809/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1424277343/2000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (373106671/1000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (297/320) (6151293/16777216) (1424277343/2000000000) (373106671/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (143/160) ≤ t) (h4 : t ≤ (583/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (143/160) ≤ t ∧ t ≤ (583/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2 : (649593/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (662151/1048576) := imul_nn (649593/1048576) (662151/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1281/2048) (6279/1048576) (by norm_num) hx2
  have hc2 : (4035783961/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (162836667/200000000) := cos_encl2 _ (1281/2048) (isub (4035783961/5000000000) (162836667/200000000) (imul_nn (8106627963/10000000000) (8106773309/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-35060041/10000000000) (35060041/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2322513/4000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5903476153/10000000000) := sin_encl2 _ (1281/2048) (iadd (2322513/4000000) (5903476153/10000000000) (imul_nn (146370671/250000000) (5854931813/10000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-2427217/500000000) (2427217/500000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1366370353/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (225351321/400000000) := imul_nn (1366370353/2500000000) (225351321/400000000) hp2 hc2 (by norm_num)
  have hi2 : (982898533/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4084940371/10000000000) := imul_nn (982898533/2500000000) (4084940371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3866370353/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (625351321/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (982898533/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4084940371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (1029339/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1049381/1048576) := imul_nn (1029339/1048576) (1049381/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1015/1024) (10021/1048576) (by norm_num) hx3
  have hc3 : (337285013/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5556731357/10000000000) := cos_encl2 _ (1015/1024) (isub (337285013/625000000) (5556731357/10000000000) (imul_nn (5476520731/10000000000) (2738385417/5000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-79960523/10000000000) (79960523/10000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4157087811/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2104809547/2500000000) := sin_encl2 _ (1015/1024) (iadd (4157087811/5000000000) (2104809547/2500000000) (imul_nn (8366515863/10000000000) (8366897947/10000000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-52340241/10000000000) (52340241/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (727237437/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3099908389/10000000000) := imul_nn (727237437/2500000000) (3099908389/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4481654637/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (587100253/1250000000) := imul_nn (4481654637/10000000000) (587100253/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (459360779/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9366845707/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8413248769/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1756348479/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4 : (649593/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (662151/524288) := imul_nn (649593/524288) (662151/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1281/1024) (6279/524288) (by norm_num) hx4
  have hc4 : (3030039703/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1628822107/5000000000) := cos_encl2 _ (1281/1024) (isub (3030039703/10000000000) (1628822107/5000000000) (imul_nn (3143729223/10000000000) (1571977347/5000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-1421119/125000000) (1421119/125000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9454587437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9530573751/10000000000) := sin_encl2 _ (1281/1024) (iadd (9454587437/10000000000) (9530573751/10000000000) (imul_nn (47461201/50000000) (2373230247/2500000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-37652763/10000000000) (37652763/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (694639443/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1559765871/10000000000) := imul_nn (694639443/5000000000) (1559765871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4334946071/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4563255743/10000000000) := imul_nn (4334946071/10000000000) (4563255743/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9881855023/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4058691457/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (318704871/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6672499069/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5 : (1508061/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1537315/1048576) := imul_nn (1508061/1048576) (1537315/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1487/1024) (14627/1048576) (by norm_num) hx5
  have hc5 : (10450687/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (264442071/2000000000) := cos_encl2 _ (1487/1024) (isub (10450687/100000000) (264442071/2000000000) (imul_nn (147947743/1250000000) (1183697111/10000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-34628311/2500000000) (34628311/2500000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4956108989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9946207783/10000000000) := sin_encl2 _ (1487/1024) (iadd (4956108989/5000000000) (9946207783/10000000000) (imul_nn (2482182459/2500000000) (397187837/400000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-8255929/5000000000) (8255929/5000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (211321669/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (281153099/5000000000) := imul_nn (211321669/5000000000) (281153099/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4008667471/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (845979501/2000000000) := imul_nn (4008667471/10000000000) (845979501/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2523294173/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20855763483/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16756862311/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17574895643/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6 : (839499/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (855733/524288) := imul_nn (839499/524288) (855733/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3311/2048) (8117/524288) (by norm_num) hx6
  have hc6 : (-122704829/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-76039083/2500000000) := cos_encl2 _ (3311/2048) (isub (-122704829/2000000000) (-76039083/2500000000) (imul_py (-57358467/1250000000) (-458812741/10000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-154656409/10000000000) (154656409/10000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9981165113/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (124957133/125000000) := sin_encl2 _ (3311/2048) (iadd (9981165113/10000000000) (124957133/125000000) (imul_nn (62426683/62500000) (9989466473/10000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-7104167/10000000000) (7104167/10000000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-236831241/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-55508133/5000000000) := imul_px (-236831241/10000000000) (-55508133/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (227693699/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (19294271/50000000) := imul_nn (227693699/625000000) (19294271/50000000) hp6 hs6 (by norm_num)
  have hS6 : (19949522143/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20744747217/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4079992299/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21433749843/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp68 rp69 h1 h2
  have hx7 : (1823595/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1858709/1048576) := imul_nn (1823595/1048576) (1858709/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (899/512) (17557/1048576) (by norm_num) hx7
  have hc7 : (-1002331309/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-837624779/5000000000) := cos_encl2 _ (899/512) (isub (-1002331309/5000000000) (-837624779/5000000000) (imul_py (-28751329/156250000) (-22997839/125000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-82288781/5000000000) (82288781/5000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1224632367/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9860056271/10000000000) := sin_encl2 _ (899/512) (iadd (1224632367/1250000000) (9860056271/10000000000) (imul_nn (1965573739/2000000000) (614327907/625000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-30809759/10000000000) (30809759/10000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-356494731/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-140168913/2500000000) := imul_px (-356494731/5000000000) (-140168913/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3278897991/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (43836031/125000000) := imul_nn (3278897991/10000000000) (43836031/125000000) hp7 hs7 (by norm_num)
  have hS7 : (19236532681/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4036814313/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11839429743/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24940632323/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9461283547/10000000000) (-8415983047/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4232596133/2000000000) (22719357257/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2495463117/5000000000) (-981182391/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1677692721/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (5189322323/5000000000) := iadd (1677692721/2500000000) (5189322323/5000000000) (iadd (5850848559/5000000000) (1430337421/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17192651083/10000000000) (4596606923/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5845460701/5000000000) (-414380041/400000000) hM hI7 (by norm_num)
  have f3 := icmul (22952285937/10000000000) (306852217/125000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (750993687/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (7125063157/10000000000) := isub (750993687/2500000000) (7125063157/10000000000) (isub (6888038027/2500000000) (15038674547/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1677692721/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (750993687/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (9/16) (583/640) (2983539/8388608) (1677692721/2500000000) (750993687/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (583/640) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (583/640) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2 : (330871/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (337289/524288) := imul_nn (330871/524288) (337289/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1305/2048) (3209/524288) (by norm_num) hx2
  have hc2 : (320041601/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (126156577/156250000) := cos_encl2 _ (1305/2048) (isub (320041601/400000000) (126156577/156250000) (imul_nn (4018727599/5000000000) (1607521151/2000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-36415173/10000000000) (36415173/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1475055449/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2999362247/5000000000) := sin_encl2 _ (1305/2048) (iadd (1475055449/2500000000) (2999362247/5000000000) (imul_nn (5949417423/10000000000) (5949528867/10000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-49195627/10000000000) (49195627/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5476720313/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (44694879/80000000) := imul_nn (5476720313/10000000000) (44694879/80000000) hp2 hc2 (by norm_num)
  have hi2 : (161548321/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (830169589/2000000000) := imul_nn (161548321/400000000) (830169589/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15476720313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (124694879/80000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (161548321/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (830169589/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3 : (262345/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267319/262144) := imul_nn (262345/262144) (267319/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2069/2048) (2487/262144) (by norm_num) hx3
  have hc3 : (5235864591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5396809919/10000000000) := cos_encl2 _ (2069/2048) (isub (5235864591/10000000000) (5396809919/10000000000) (imul_nn (2658108813/5000000000) (1329114221/2500000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-16070607/2000000000) (16070607/2000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8418849403/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8520106637/10000000000) := sin_encl2 _ (2069/2048) (iadd (8418849403/10000000000) (8520106637/10000000000) (imul_nn (8469287439/10000000000) (8469668601/10000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-12609509/2500000000) (12609509/2500000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1435597259/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (602138749/2000000000) := imul_nn (1435597259/5000000000) (602138749/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2308324999/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2376536523/5000000000) := imul_nn (2308324999/5000000000) (2376536523/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18347914831/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (929877681/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8655358023/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8903920991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4 : (662085/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (674747/524288) := imul_nn (662085/524288) (674747/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2611/2048) (6331/524288) (by norm_num) hx4
  have hc4 : (560046381/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515728737/5000000000) := cos_encl2 _ (2611/2048) (isub (560046381/2000000000) (1515728737/5000000000) (imul_nn (2915738391/10000000000) (728987747/2500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-57753243/5000000000) (57753243/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4764754847/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4800314891/5000000000) := sin_encl2 _ (2611/2048) (iadd (4764754847/5000000000) (4800314891/5000000000) (imul_nn (119559013/125000000) (2391354609/2500000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-17605673/5000000000) (17605673/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1312025533/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (181433407/1250000000) := imul_nn (1312025533/10000000000) (181433407/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2232486533/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (919359739/2000000000) := imul_nn (2232486533/5000000000) (919359739/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4914985091/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5012255219/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13120331089/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6750359843/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp76 rp77 h1 h2
  have hx5 : (768657/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (783215/524288) := imul_nn (768657/524288) (783215/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3031/2048) (7279/524288) (by norm_num) hx5
  have hc5 : (768559571/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4082713/39062500) := cos_encl2 _ (3031/2048) (isub (768559571/10000000000) (4082713/39062500) (imul_nn (453411673/5000000000) (906910753/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-5530551/400000000) (5530551/400000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9945239757/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9971381913/10000000000) := sin_encl2 _ (3031/2048) (iadd (9945239757/10000000000) (9971381913/10000000000) (imul_nn (1991566187/2000000000) (1991758147/2000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-6295589/5000000000) (6295589/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (318733817/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (444489119/10000000000) := imul_nn (318733817/10000000000) (444489119/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (164977933/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2120301747/5000000000) := imul_nn (164977933/400000000) (2120301747/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (19978674181/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4098701999/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8622389707/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (887066159/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9606332811/10000000000) (-4526418369/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (15708916247/10000000000) (16466165577/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (318733817/2000000000) (444489119/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7696252521/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4817887217/5000000000) := iadd (7696252521/10000000000) (4817887217/5000000000) (iadd (1525645859/2500000000) (7413328839/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18199323511/10000000000) (3804107793/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8316245241/10000000000) (-7814040671/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (164977933/80000000) (2120301747/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (601293339/1250000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6714542581/10000000000) := isub (601293339/1250000000) (6714542581/10000000000) (isub (13006682091/5000000000) (13668392103/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7696252521/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (601293339/1250000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (35/64) (297/320) (7134971/16777216) (7696252521/10000000000) (601293339/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (583/640) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (583/640) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2 : (330871/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (337289/524288) := imul_nn (330871/524288) (337289/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1305/2048) (3209/524288) (by norm_num) hx2
  have hc2 : (320041601/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (126156577/156250000) := cos_encl2 _ (1305/2048) (isub (320041601/400000000) (126156577/156250000) (imul_nn (4018727599/5000000000) (1607521151/2000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-36415173/10000000000) (36415173/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1475055449/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2999362247/5000000000) := sin_encl2 _ (1305/2048) (iadd (1475055449/2500000000) (2999362247/5000000000) (imul_nn (5949417423/10000000000) (5949528867/10000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-49195627/10000000000) (49195627/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5417725027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (221067129/400000000) := imul_nn (5417725027/10000000000) (221067129/400000000) hp2 hc2 (by norm_num)
  have hi2 : (1997601511/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2053067507/5000000000) := imul_nn (1997601511/5000000000) (2053067507/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15417725027/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (621067129/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1997601511/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2053067507/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3 : (262345/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267319/262144) := imul_nn (262345/262144) (267319/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2069/2048) (2487/262144) (by norm_num) hx3
  have hc3 : (5235864591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5396809919/10000000000) := cos_encl2 _ (2069/2048) (isub (5235864591/10000000000) (5396809919/10000000000) (imul_nn (2658108813/5000000000) (1329114221/2500000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-16070607/2000000000) (16070607/2000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8418849403/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8520106637/10000000000) := sin_encl2 _ (2069/2048) (iadd (8418849403/10000000000) (8520106637/10000000000) (imul_nn (8469287439/10000000000) (8469668601/10000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-12609509/2500000000) (12609509/2500000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1411164371/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2959453823/10000000000) := imul_nn (1411164371/5000000000) (2959453823/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2269038879/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2336089517/5000000000) := imul_nn (2269038879/5000000000) (2336089517/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18240053769/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1155383253/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (426664039/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (137161157/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4 : (662085/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (674747/524288) := imul_nn (662085/524288) (674747/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2611/2048) (6331/524288) (by norm_num) hx4
  have hc4 : (560046381/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1515728737/5000000000) := cos_encl2 _ (2611/2048) (isub (560046381/2000000000) (1515728737/5000000000) (imul_nn (2915738391/10000000000) (728987747/2500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-57753243/5000000000) (57753243/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4764754847/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4800314891/5000000000) := sin_encl2 _ (2611/2048) (iadd (4764754847/5000000000) (4800314891/5000000000) (imul_nn (119559013/125000000) (2391354609/2500000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-17605673/5000000000) (17605673/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1283911579/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (355091317/2500000000) := imul_nn (1283911579/10000000000) (355091317/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2184649033/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2249149329/5000000000) := imul_nn (2184649033/5000000000) (2249149329/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4880991337/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4976624329/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6451289423/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6638306353/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5 : (768657/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (783215/524288) := imul_nn (768657/524288) (783215/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3031/2048) (7279/524288) (by norm_num) hx5
  have hc5 : (768559571/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4082713/39062500) := cos_encl2 _ (3031/2048) (isub (768559571/10000000000) (4082713/39062500) (imul_nn (453411673/5000000000) (906910753/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-5530551/400000000) (5530551/400000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9945239757/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9971381913/10000000000) := sin_encl2 _ (3031/2048) (iadd (9945239757/10000000000) (9971381913/10000000000) (imul_nn (1991566187/2000000000) (1991758147/2000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-6295589/5000000000) (6295589/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (310818401/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (43345073/1000000000) := imul_nn (310818401/10000000000) (43345073/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4022022033/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (64613951/156250000) := imul_nn (4022022033/10000000000) (64613951/156250000) hp5 hs5 (by norm_num)
  have hS5 : (19834783749/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10169974023/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16924600879/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1741190557/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9216538959/10000000000) (-867771789/1000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (15417253613/10000000000) (8080212429/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (310818401/2000000000) (43345073/200000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7754806659/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4824980309/5000000000) := iadd (7754806659/10000000000) (4824980309/5000000000) (iadd (3100357327/5000000000) (935338371/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18068248321/10000000000) (18878014281/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-493110607/625000000) (-1851128221/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (4022022033/2000000000) (64613951/31250000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (959259377/2000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1664418457/2500000000) := isub (959259377/2000000000) (1664418457/2500000000) (isub (5094552241/2000000000) (26767783993/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7754806659/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (959259377/2000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (297/320) (3478891/8388608) (7754806659/10000000000) (959259377/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (143/160) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (583/640) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        rcases le_total t (231/256) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g5 | g5
      · 
        rcases le_total t (1177/1280) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (583/640) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      rcases le_total σ (35/64) with g8 | g8
      · 
        exact bx7 σ t g1 g8 g7 h4
      · 
        exact bx8 σ t g8 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (143/160) ≤ |s.im| → |s.im| ≤ (297/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c17
end EM

#print axioms EM.RB_T110_c17.zeta_ne_zero_rect
