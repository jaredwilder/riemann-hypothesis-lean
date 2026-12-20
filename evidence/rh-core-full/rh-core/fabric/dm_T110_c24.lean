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

namespace RB_T110_c24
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

theorem pt0 : ((7817433019/10000000000) ≤ Real.cos (1379/2048) ∧ Real.cos (1379/2048) ≤ (390871651/500000000)) ∧ ((3118001803/5000000000) ≤ Real.sin (1379/2048) ∧ Real.sin (1379/2048) ≤ (6236003607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((556803059/2500000000) ≤ Real.cos (2757/2048) ∧ Real.cos (2757/2048) ≤ (2227212237/10000000000)) ∧ ((9748821757/10000000000) ≤ Real.sin (2757/2048) ∧ Real.sin (2757/2048) ≤ (4874410879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((39039831/5000000000) ≤ Real.cos (3201/2048) ∧ Real.cos (3201/2048) ≤ (78079663/10000000000)) ∧ ((9999695173/10000000000) ≤ Real.sin (3201/2048) ∧ Real.sin (3201/2048) ≤ (4999847587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1681471623/10000000000) ≤ Real.cos (3563/2048) ∧ Real.cos (3563/2048) ≤ (-840735811/5000000000)) ∧ ((4928809521/5000000000) ≤ Real.sin (3563/2048) ∧ Real.sin (3563/2048) ≤ (9857619043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4338260517/10000000000) ≤ Real.cos (517/256) ∧ Real.cos (517/256) ≤ (-1084565129/2500000000)) ∧ ((70390363/78125000) ≤ Real.sin (517/256) ∧ Real.sin (517/256) ≤ (1801993293/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((3881161581/5000000000) ≤ Real.cos (1397/2048) ∧ Real.cos (1397/2048) ≤ (7762323163/10000000000)) ∧ ((1576117443/2500000000) ≤ Real.sin (1397/2048) ∧ Real.sin (1397/2048) ≤ (6304469773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((4703979123/10000000000) ≤ Real.cos (1107/1024) ∧ Real.cos (1107/1024) ≤ (1175994781/2500000000)) ∧ ((8824544203/10000000000) ≤ Real.sin (1107/1024) ∧ Real.sin (1107/1024) ≤ (2206136051/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((2050732177/10000000000) ≤ Real.cos (1397/1024) ∧ Real.cos (1397/1024) ≤ (1025366089/5000000000)) ∧ ((9787466349/10000000000) ≤ Real.sin (1397/1024) ∧ Real.sin (1397/1024) ≤ (195749327/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-7937141/625000000) ≤ Real.cos (3243/2048) ∧ Real.cos (3243/2048) ≤ (-25398851/2000000000)) ∧ ((999919359/1000000000) ≤ Real.sin (3243/2048) ∧ Real.sin (3243/2048) ≤ (9999193591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-1912026609/10000000000) ≤ Real.cos (3611/2048) ∧ Real.cos (3611/2048) ≤ (-119501663/625000000)) ∧ ((9815505807/10000000000) ≤ Real.sin (3611/2048) ∧ Real.sin (3611/2048) ≤ (613469113/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((482828117/625000000) ≤ Real.cos (1409/2048) ∧ Real.cos (1409/2048) ≤ (7725249873/10000000000)) ∧ ((6349843651/10000000000) ≤ Real.sin (1409/2048) ∧ Real.sin (1409/2048) ≤ (1587460913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((924381907/2000000000) ≤ Real.cos (2233/2048) ∧ Real.cos (2233/2048) ≤ (144434673/312500000)) ∧ ((8867804251/10000000000) ≤ Real.sin (2233/2048) ∧ Real.sin (2233/2048) ≤ (2216951063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1935897119/10000000000) ≤ Real.cos (1409/1024) ∧ Real.cos (1409/1024) ≤ (12099357/62500000)) ∧ ((2452706443/2500000000) ≤ Real.sin (1409/1024) ∧ Real.sin (1409/1024) ≤ (9810825773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-268566937/10000000000) ≤ Real.cos (409/256) ∧ Real.cos (409/256) ≤ (-33570867/1250000000)) ∧ ((9996392939/10000000000) ≤ Real.sin (409/256) ∧ Real.sin (409/256) ≤ (499819647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-16096691/78125000) ≤ Real.cos (1821/1024) ∧ Real.cos (1821/1024) ≤ (-2060376447/10000000000)) ∧ ((9785440659/10000000000) ≤ Real.sin (1821/1024) ∧ Real.sin (1821/1024) ≤ (489272033/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((72825541/156250000) ≤ Real.cos (139/128) ∧ Real.cos (139/128) ≤ (37286677/80000000)) ∧ ((2211851891/2500000000) ≤ Real.sin (139/128) ∧ Real.sin (139/128) ≤ (1769481513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((996674433/5000000000) ≤ Real.cos (1403/1024) ∧ Real.cos (1403/1024) ≤ (1993348867/10000000000)) ∧ ((2449828569/2500000000) ≤ Real.sin (1403/1024) ∧ Real.sin (1403/1024) ≤ (9799314277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-50056619/2500000000) ≤ Real.cos (1629/1024) ∧ Real.cos (1629/1024) ≤ (-8009059/400000000)) ∧ ((4998997633/5000000000) ≤ Real.sin (1629/1024) ∧ Real.sin (1629/1024) ≤ (9997995267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-994325559/5000000000) ≤ Real.cos (3627/2048) ∧ Real.cos (3627/2048) ≤ (-1988651117/10000000000)) ∧ ((9800268707/10000000000) ≤ Real.sin (3627/2048) ∧ Real.sin (3627/2048) ≤ (2450067177/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (77/80) ≤ t) (h4 : t ≤ (627/640)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/80) ≤ t ∧ t ≤ (627/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (699561/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (712535/1048576) := imul_nn (699561/1048576) (712535/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1379/2048) (6487/1048576) (by norm_num) hx2
  have hc2 : (7778704477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1571202393/2000000000) := cos_encl2 _ (1379/2048) (isub (7778704477/10000000000) (1571202393/2000000000) (imul_nn (3908641711/5000000000) (390871651/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-7715789/2000000000) (7715789/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1546880459/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3142183021/5000000000) := sin_encl2 _ (1379/2048) (iadd (1546880459/2500000000) (3142183021/5000000000) (imul_nn (6235884271/10000000000) (6236003607/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9672487/2000000000) (9672487/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1331132849/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5436007463/10000000000) := imul_nn (1331132849/2500000000) (5436007463/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (847073041/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1087124767/2500000000) := imul_nn (847073041/2000000000) (1087124767/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3831132849/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15436007463/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (847073041/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1087124767/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1108779/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1128661/1048576) := imul_nn (1108779/1048576) (1128661/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2185/2048) (9941/1048576) (by norm_num) hx3
  have hc3 : (4745222261/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2455740657/5000000000) := cos_encl2 _ (2185/2048) (isub (4745222261/10000000000) (2455740657/5000000000) (imul_nn (1207060823/2500000000) (4828460283/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-83021031/10000000000) (83021031/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1088860377/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1760565753/2000000000) := sin_encl2 _ (2185/2048) (iadd (1088860377/1250000000) (1760565753/2000000000) (imul_nn (109458239/125000000) (8757052661/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5722013/1250000000) (5722013/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (130107033/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2739945689/10000000000) := imul_nn (130107033/500000000) (2739945689/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4776792663/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (98215879/200000000) := imul_nn (4776792663/10000000000) (98215879/200000000) hp3 hs3 (by norm_num)
  have hS3 : (2240834007/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (70999817/39062500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2253039467/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4629646509/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1399059/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1424109/1048576) := imul_nn (1399059/1048576) (1424109/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2757/2048) (12525/1048576) (by norm_num) hx4
  have hc4 : (2110605907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2343659679/10000000000) := cos_encl2 _ (2757/2048) (isub (2110605907/10000000000) (2343659679/10000000000) (imul_nn (2227053349/10000000000) (2227212237/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-58223721/5000000000) (58223721/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9721522747/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4887712649/5000000000) := sin_encl2 _ (2757/2048) (iadd (9721522747/10000000000) (4887712649/5000000000) (imul_nn (9748126287/10000000000) (4874410879/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1330177/500000000) (1330177/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (988906967/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1122148443/10000000000) := imul_nn (988906967/10000000000) (1122148443/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1138734799/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4680491101/10000000000) := imul_nn (1138734799/2500000000) (4680491101/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18915579023/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3859620319/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1695887133/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13939784119/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (406083/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (413373/262144) := imul_nn (406083/262144) (413373/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3201/2048) (3645/262144) (by norm_num) hx5
  have hc5 : (-60969363/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10856057/500000000) := cos_encl2 _ (3201/2048) (isub (-60969363/10000000000) (10856057/500000000) (imul_nn (39036057/5000000000) (78079663/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-139041477/10000000000) (139041477/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997642851/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000780839/10000000000) := sin_encl2 _ (3201/2048) (iadd (9997642851/10000000000) (10000780839/10000000000) (imul_nn (2499682129/2500000000) (4999847587/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-217133/2000000000) (217133/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-25928893/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (92336717/10000000000) := imul_px (-25928893/10000000000) (92336717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2073090359/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4253106193/10000000000) := imul_nn (2073090359/5000000000) (4253106193/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1888965013/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2423804789/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8856638891/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2274111289/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1807879/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1840633/1048576) := imul_nn (1807879/1048576) (1840633/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3563/2048) (16377/1048576) (by norm_num) hx6
  have hc6 : (-917715557/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-190913381/1250000000) := cos_encl2 _ (3563/2048) (isub (-917715557/5000000000) (-190913381/1250000000) (imul_py (-1681471623/10000000000) (-1681266539/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-153959491/10000000000) (153959491/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9830154977/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9883880813/10000000000) := sin_encl2 _ (3563/2048) (iadd (9830154977/10000000000) (9883880813/10000000000) (imul_nn (9856416747/10000000000) (9857619043/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2626177/1000000000) (2626177/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-17712727/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-573290447/10000000000) := imul_px (-17712727/250000000) (-573290447/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (184492501/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3815353921/10000000000) := imul_nn (184492501/500000000) (3815353921/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (363622821/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3763429573/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10701563901/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22008244233/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1963891/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1998989/1048576) := imul_nn (1963891/1048576) (1998989/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1935/1024) (17549/1048576) (by norm_num) hx7
  have hc7 : (-1646846011/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2975403691/10000000000) := cos_encl2 _ (1935/1024) (isub (-1646846011/5000000000) (-2975403691/10000000000) (imul_py (-626953473/2000000000) (-783582087/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-158924657/10000000000) (158924657/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1888433071/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4774211183/5000000000) := sin_encl2 _ (1935/1024) (iadd (1888433071/2000000000) (4774211183/5000000000) (imul_nn (4747314459/5000000000) (9495958803/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-52463563/10000000000) (52463563/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1171452833/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-256639053/2500000000) := imul_px (-1171452833/10000000000) (-256639053/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3257680137/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (424505629/1250000000) := imul_nn (3257680137/10000000000) (424505629/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (17009688217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17790591653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24660807939/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5080857853/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2098685/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2136579/1048576) := imul_nn (2098685/1048576) (2136579/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (517/256) (18947/1048576) (by norm_num) hx8
  have hc8 : (-450106401/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-834949761/2000000000) := cos_encl2 _ (517/256) (isub (-450106401/1000000000) (-834949761/2000000000) (imul_py (-4338260517/10000000000) (-2168776149/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-162803493/10000000000) (162803493/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1786021281/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4544177827/5000000000) := sin_encl2 _ (517/256) (iadd (1786021281/2000000000) (4544177827/5000000000) (imul_nn (4504247797/5000000000) (1801993293/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-78389189/10000000000) (78389189/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-29824889/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1338914309/10000000000) := imul_px (-29824889/200000000) (-1338914309/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (114561597/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3011056919/10000000000) := imul_nn (114561597/400000000) (3011056919/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (15518443767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (514114917/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3440605983/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3551918273/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1542344751/2000000000) (-7031794831/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (26492666069/10000000000) (5567631893/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-29824889/25000000) (-1338914309/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3425493357/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (5047525081/5000000000) := iadd (3425493357/5000000000) (5047525081/5000000000) (iadd (9390471157/5000000000) (10403182317/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (119492017/80000000) (2014687831/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3329923381/2500000000) (-779512293/625000000) hM hI8 (by norm_num)
  have f3 := icmul (114561597/50000000) (3011056919/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3320243461/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1631219193/2500000000) := isub (3320243461/10000000000) (1631219193/2500000000) (isub (27408698813/10000000000) (7359299043/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3425493357/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3320243461/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (17/32) (35/64) (627/640) (347403/1048576) (3425493357/5000000000) (3320243461/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (77/80) ≤ t) (h4 : t ≤ (627/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/80) ≤ t ∧ t ≤ (627/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (699561/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (712535/1048576) := imul_nn (699561/1048576) (712535/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1379/2048) (6487/1048576) (by norm_num) hx2
  have hc2 : (7778704477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1571202393/2000000000) := cos_encl2 _ (1379/2048) (isub (7778704477/10000000000) (1571202393/2000000000) (imul_nn (3908641711/5000000000) (390871651/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-7715789/2000000000) (7715789/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1546880459/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3142183021/5000000000) := sin_encl2 _ (1379/2048) (iadd (1546880459/2500000000) (3142183021/5000000000) (imul_nn (6235884271/10000000000) (6236003607/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9672487/2000000000) (9672487/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5267175491/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1344362699/2500000000) := imul_nn (5267175491/10000000000) (1344362699/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4189741809/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (53770713/125000000) := imul_nn (4189741809/10000000000) (53770713/125000000) hp2 hs2 (by norm_num)
  have hS2 : (15267175491/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3844362699/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4189741809/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (53770713/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (1108779/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1128661/1048576) := imul_nn (1108779/1048576) (1128661/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2185/2048) (9941/1048576) (by norm_num) hx3
  have hc3 : (4745222261/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2455740657/5000000000) := cos_encl2 _ (2185/2048) (isub (4745222261/10000000000) (2455740657/5000000000) (imul_nn (1207060823/2500000000) (4828460283/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-83021031/10000000000) (83021031/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1088860377/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1760565753/2000000000) := sin_encl2 _ (2185/2048) (iadd (1088860377/1250000000) (1760565753/2000000000) (imul_nn (109458239/125000000) (8757052661/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5722013/1250000000) (5722013/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2557853997/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2693313711/10000000000) := imul_nn (2557853997/10000000000) (2693313711/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (586936863/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2413607819/5000000000) := imul_nn (586936863/1250000000) (2413607819/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1114064343/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18070764507/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8885236713/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4564436339/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (1399059/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1424109/1048576) := imul_nn (1399059/1048576) (1424109/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2757/2048) (12525/1048576) (by norm_num) hx4
  have hc4 : (2110605907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2343659679/10000000000) := cos_encl2 _ (2757/2048) (isub (2110605907/10000000000) (2343659679/10000000000) (imul_nn (2227053349/10000000000) (2227212237/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-58223721/5000000000) (58223721/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9721522747/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4887712649/5000000000) := sin_encl2 _ (2757/2048) (iadd (9721522747/10000000000) (4887712649/5000000000) (imul_nn (9748126287/10000000000) (4874410879/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1330177/500000000) (1330177/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (483858383/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (549051543/5000000000) := imul_nn (483858383/5000000000) (549051543/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4457336411/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2290098853/5000000000) := imul_nn (4457336411/10000000000) (2290098853/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9396373127/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19168867593/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3335643281/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (856816899/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (406083/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (413373/262144) := imul_nn (406083/262144) (413373/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3201/2048) (3645/262144) (by norm_num) hx5
  have hc5 : (-60969363/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10856057/500000000) := cos_encl2 _ (3201/2048) (isub (-60969363/10000000000) (10856057/500000000) (imul_nn (39036057/5000000000) (78079663/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-139041477/10000000000) (139041477/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997642851/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000780839/10000000000) := sin_encl2 _ (3201/2048) (iadd (9997642851/10000000000) (10000780839/10000000000) (imul_nn (2499682129/2500000000) (4999847587/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-217133/2000000000) (217133/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-12642489/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (45021819/5000000000) := imul_px (-12642489/5000000000) (45021819/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1010803681/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (259217817/625000000) := imul_nn (1010803681/2500000000) (259217817/625000000) hp5 hs5 (by norm_num)
  have hS5 : (4691865319/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19258911231/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2173223481/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (279008679/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1090836769/1250000000) (-2052691077/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (16733820803/10000000000) (8746922087/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (-12642489/1000000000) (45021819/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7880701761/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1216662257/1250000000) := iadd (7880701761/10000000000) (1216662257/1250000000) (iadd (8007126651/10000000000) (4641539933/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9031840739/5000000000) (18867714597/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8091251691/10000000000) (-7606282183/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1010803681/500000000) (259217817/125000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4932538301/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1685723167/2500000000) := isub (4932538301/10000000000) (1685723167/2500000000) (isub (25669963661/10000000000) (1684935393/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7880701761/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4932538301/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (627/640) (3478891/8388608) (7880701761/10000000000) (4932538301/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (627/640) ≤ t) (h4 : t ≤ (253/256)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (253/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359237/524288) := imul_nn (356027/524288) (359237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (1605/524288) (by norm_num) hx2
  have hc2 : (154859739/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3890811501/5000000000) := cos_encl2 _ (1397/2048) (isub (154859739/200000000) (3890811501/5000000000) (imul_nn (7762286789/10000000000) (7762323163/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-19299839/10000000000) (19299839/10000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (196271171/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6328232531/10000000000) := sin_encl2 _ (1397/2048) (iadd (196271171/312500000) (6328232531/10000000000) (imul_nn (630444023/1000000000) (6304469773/10000000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-11881379/5000000000) (11881379/5000000000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (662510339/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2692266821/5000000000) := imul_nn (662510339/1250000000) (2692266821/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (134347823/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1094713177/2500000000) := imul_nn (134347823/312500000) (1094713177/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1912510339/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7692266821/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (134347823/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1094713177/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (569279/524288) := imul_nn (564289/524288) (569279/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1107/1024) (2495/524288) (by norm_num) hx3
  have hc3 : (4661931309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4745973673/10000000000) := cos_encl2 _ (1107/1024) (isub (4661931309/10000000000) (4745973673/10000000000) (imul_nn (2351962929/5000000000) (1175994781/2500000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-41994549/10000000000) (41994549/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (440102941/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34558319/39062500) := sin_encl2 _ (1107/1024) (iadd (440102941/500000000) (34558319/39062500) (imul_nn (220611107/250000000) (2206136051/2500000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-1119273/500000000) (1119273/500000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (511293269/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (330951837/1250000000) := imul_nn (511293269/2000000000) (330951837/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2413395399/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2467698159/5000000000) := imul_nn (2413395399/5000000000) (2467698159/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17856549057/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9016074169/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4562960567/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4657124513/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (359237/262144) := imul_nn (356027/262144) (359237/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1397/1024) (1605/262144) (by norm_num) hx4
  have hc4 : (398153821/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110656813/10000000000) := cos_encl2 _ (1397/1024) (isub (398153821/2000000000) (2110656813/10000000000) (imul_nn (102534687/500000000) (1025366089/5000000000) pt31.1 hd4.1 (by norm_num)) (imul_px (-11984927/2000000000) (11984927/2000000000) pt31.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774727111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9800022141/10000000000) := sin_encl2 _ (1397/1024) (iadd (9774727111/10000000000) (9800022141/10000000000) (imul_nn (4893641451/5000000000) (195749327/200000000) pt31.2 hd4.1 (by norm_num)) (imul_px (-12555791/10000000000) (12555791/10000000000) pt31.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (932758423/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (505293127/5000000000) := imul_nn (932758423/10000000000) (505293127/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2289933831/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4692268113/10000000000) := imul_nn (2289933831/5000000000) (4692268113/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (469732687/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (37192841/19531250) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3426447199/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14006517139/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (826495/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (833921/524288) := imul_nn (826495/524288) (833921/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3243/2048) (3713/524288) (by norm_num) hx5
  have hc5 : (-494521/25000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-28088463/5000000000) := cos_encl2 _ (3243/2048) (isub (-494521/25000000) (-28088463/5000000000) (imul_py (-7937141/625000000) (-12699107/1000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-1106471/156250000) (1106471/156250000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1999608693/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000092963/10000000000) := sin_encl2 _ (3243/2048) (iadd (1999608693/2000000000) (10000092963/10000000000) (imul_nn (9998942837/10000000000) (9999193591/10000000000) pt32.2 hd5.1 (by norm_num)) (imul_nx (-224843/2500000000) (224843/2500000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-16824689/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1164873/500000000) := imul_px (-16824689/2000000000) (-1164873/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4146346859/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (850562731/2000000000) := imul_nn (4146346859/10000000000) (850562731/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3741036807/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4754859283/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3570427131/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9129665397/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (230079/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (232129/131072) := imul_nn (230079/131072) (232129/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3611/2048) (1025/131072) (by norm_num) hx6
  have hc6 : (-397757027/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1835209617/10000000000) := cos_encl2 _ (3611/2048) (isub (-397757027/2000000000) (-1835209617/10000000000) (imul_py (-1912026609/10000000000) (-1911968143/10000000000) pt33.1 hd6.1 (by norm_num)) (imul_px (-38379263/5000000000) (38379263/5000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (490012669/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1228807263/1250000000) := sin_encl2 _ (3611/2048) (iadd (490012669/500000000) (1228807263/1250000000) (imul_nn (2453801419/2500000000) (613469113/625000000) pt33.2 hd6.1 (by norm_num)) (imul_nx (-1869037/1250000000) (1869037/1250000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-383853231/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-13777297/200000000) := imul_px (-383853231/5000000000) (-13777297/200000000) hp6 hc6 (by norm_num)
  have hi6 : (3678626147/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (758946361/2000000000) := imul_nn (3678626147/10000000000) (758946361/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (17937477573/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9165286141/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10765380901/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22054062599/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4296227879/5000000000) (-325116781/400000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10546709101/5000000000) (21795616553/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1151559693/2500000000) (-41331891/100000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (986840459/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1191813491/1250000000) := iadd (986840459/1250000000) (1191813491/1250000000) (iadd (3125240611/2500000000) (3416924257/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17573122559/10000000000) (18115760889/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2584460461/2500000000) (-9756126441/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11035878441/5000000000) (2276839083/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (456085817/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6381845851/10000000000) := isub (456085817/1000000000) (6381845851/10000000000) (isub (27329249/10000000) (28453602733/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (986840459/1250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (456085817/1000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (253/256) (404769/1048576) (986840459/1250000000) (456085817/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (253/256) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/256) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (718269/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724547/1048576) := imul_nn (718269/1048576) (724547/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1409/2048) (3139/1048576) (by norm_num) hx2
  have hc2 : (7706206467/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3872129331/5000000000) := cos_encl2 _ (1409/2048) (isub (7706206467/10000000000) (3872129331/5000000000) (imul_nn (965651907/1250000000) (7725249873/10000000000) pt34.1 hd2.1 (by norm_num)) (imul_px (-19008789/10000000000) (19008789/10000000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (790836127/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3186484917/5000000000) := sin_encl2 _ (1409/2048) (iadd (790836127/1250000000) (3186484917/5000000000) (imul_nn (3174907599/5000000000) (1587460913/2500000000) pt34.2 hd2.1 (by norm_num)) (imul_px (-11563091/5000000000) (11563091/5000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (82420413/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5358679197/10000000000) := imul_nn (82420413/156250000) (5358679197/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2165312643/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4409808913/10000000000) := imul_nn (2165312643/5000000000) (4409808913/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (238670413/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15358679197/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2165312643/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4409808913/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1138213/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1138213/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2233/2048) (5083/1048576) (by norm_num) hx3
  have hc3 : (4578868313/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4664896453/10000000000) := cos_encl2 _ (2233/2048) (isub (4578868313/10000000000) (4664896453/10000000000) (imul_nn (462185523/1000000000) (144434673/312500000) pt35.1 hd3.1 (by norm_num)) (imul_px (-42986917/10000000000) (42986917/10000000000) pt35.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (884529523/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4445104541/5000000000) := sin_encl2 _ (2233/2048) (iadd (884529523/1000000000) (4445104541/5000000000) (imul_nn (443385003/500000000) (2216951063/2500000000) pt35.2 hd3.1 (by norm_num)) (imul_px (-2240483/1000000000) (2240483/1000000000) pt35.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (502183407/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2602384517/10000000000) := imul_nn (502183407/2000000000) (2602384517/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4850500377/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4959540409/10000000000) := imul_nn (4850500377/10000000000) (4959540409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17785823467/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8980531857/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9181125663/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4684674661/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1436539/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1436539/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1409/1024) (6277/1048576) (by norm_num) hx4
  have hc4 : (469283183/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (99731341/500000000) := cos_encl2 _ (1409/1024) (isub (469283183/2500000000) (99731341/500000000) (imul_nn (60495701/312500000) (12099357/62500000) pt36.1 hd4.1 (by norm_num)) (imul_px (-587297/100000000) (587297/100000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9799061293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9822414467/10000000000) := sin_encl2 _ (1409/1024) (iadd (9799061293/10000000000) (9822414467/10000000000) (imul_nn (9810649987/10000000000) (9810825773/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-5794347/5000000000) (5794347/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (879515039/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (477515443/5000000000) := imul_nn (879515039/10000000000) (477515443/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2295634621/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4702989599/10000000000) := imul_nn (2295634621/5000000000) (4702989599/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9332669253/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (94580473/50000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2754478981/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14072338921/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1667841/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682687/1048576) := imul_nn (1667841/1048576) (1682687/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (409/256) (7423/1048576) (by norm_num) hx5
  have hc5 : (-339332647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3090539/156250000) := cos_encl2 _ (409/256) (isub (-339332647/10000000000) (-3090539/156250000) (imul_py (-268566937/10000000000) (-134280103/5000000000) pt37.1 hd5.1 (by norm_num)) (imul_px (-7076571/1000000000) (7076571/1000000000) pt37.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (249856031/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9998294159/10000000000) := sin_encl2 _ (409/256) (iadd (249856031/250000000) (9998294159/10000000000) (imul_nn (9996142459/10000000000) (499819647/500000000) pt37.2 hd5.1 (by norm_num)) (imul_nx (-1901219/10000000000) (1901219/10000000000) pt37.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-14431051/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-82028507/10000000000) := imul_px (-14431051/1000000000) (-82028507/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (129524063/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (531506083/1250000000) := imul_nn (129524063/312500000) (531506083/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4630256999/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18834066093/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17917164921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3664877517/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1856483/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1872925/1048576) := imul_nn (1856483/1048576) (1872925/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1821/1024) (8221/1048576) (by norm_num) hx6
  have hc6 : (-427419167/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-247949217/1250000000) := cos_encl2 _ (1821/1024) (isub (-427419167/2000000000) (-247949217/1250000000) (imul_py (-16096691/78125000) (-2060313123/10000000000) pt38.1 hd6.1 (by norm_num)) (imul_px (-76719387/10000000000) (76719387/10000000000) pt38.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884493119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4900797167/5000000000) := sin_encl2 _ (1821/1024) (iadd (4884493119/5000000000) (4900797167/5000000000) (imul_nn (1223142489/1250000000) (489272033/500000000) pt38.2 hd6.1 (by norm_num)) (imul_nx (-8076837/5000000000) (8076837/5000000000) pt38.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-103119629/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-744562359/10000000000) := imul_px (-103119629/1250000000) (-744562359/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3666889703/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (945897469/2500000000) := imul_nn (3666889703/10000000000) (945897469/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4424017741/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9044751867/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (674501707/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22107977461/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2119863719/2500000000) (-1603706431/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (21331116483/10000000000) (1377430627/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-309358887/625000000) (-2233687077/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1580383883/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9552983723/10000000000) := iadd (1580383883/2000000000) (9552983723/10000000000) (iadd (12851661607/10000000000) (14020357877/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4372173783/2500000000) (3606594807/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2072622887/2000000000) (-9780274751/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11000669109/5000000000) (2837692407/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4567430627/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1598687563/2500000000) := isub (4567430627/10000000000) (1598687563/2500000000) (isub (27268969883/10000000000) (2839608847/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1580383883/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4567430627/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (319/320) (404769/1048576) (1580383883/2000000000) (4567430627/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (627/640) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (362309/524288) := imul_nn (356027/524288) (362309/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (3141/524288) (by norm_num) hx2
  have hc2 : (7705774733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7781725797/10000000000) := cos_encl2 _ (1403/2048) (isub (7705774733/10000000000) (7781725797/10000000000) (imul_nn (7743680779/10000000000) (7743819751/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-18953023/5000000000) (18953023/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6280677231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (796697119/1250000000) := sin_encl2 _ (1403/2048) (iadd (6280677231/10000000000) (796697119/1250000000) (imul_nn (6327070317/10000000000) (3163591933/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-23196543/5000000000) (23196543/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1304448187/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5326601813/10000000000) := imul_nn (1304448187/2500000000) (5326601813/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2126409949/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1090680507/2500000000) := imul_nn (2126409949/5000000000) (1090680507/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3804448187/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15326601813/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2126409949/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1090680507/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (574399/524288) := imul_nn (564289/524288) (574399/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (5055/524288) (by norm_num) hx3
  have hc3 : (4575314401/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4746138209/10000000000) := cos_encl2 _ (139/128) (isub (4575314401/10000000000) (4746138209/10000000000) (imul_nn (932123597/2000000000) (37286677/80000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-2665737/312500000) (2665737/312500000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4401029103/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8892345689/10000000000) := sin_encl2 _ (139/128) (iadd (4401029103/5000000000) (8892345689/10000000000) (imul_nn (884699633/1000000000) (1769481513/2000000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-11234531/2500000000) (11234531/2500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (616566811/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1301322177/5000000000) := imul_nn (616566811/2500000000) (1301322177/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2372320887/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4876304119/10000000000) := imul_nn (2372320887/5000000000) (4876304119/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2210507499/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17929246167/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1124682709/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9239026147/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (362309/262144) := imul_nn (356027/262144) (362309/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (3141/262144) (by norm_num) hx4
  have hc4 : (1875790743/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110763899/10000000000) := cos_encl2 _ (1403/1024) (isub (1875790743/10000000000) (2110763899/10000000000) (imul_nn (79728231/400000000) (1993348867/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-14676879/1250000000) (14676879/1250000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774726609/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613949907/625000000) := sin_encl2 _ (1403/1024) (iadd (9774726609/10000000000) (613949907/625000000) (imul_nn (2449652711/2500000000) (9799314277/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-4776847/2000000000) (4776847/2000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (860053573/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (494490811/5000000000) := imul_nn (860053573/10000000000) (494490811/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4481730481/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (920516293/2000000000) := imul_nn (4481730481/10000000000) (920516293/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3708822713/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18918227789/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13479192153/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3460401903/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (826669/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (841427/524288) := imul_nn (826669/524288) (841427/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (7379/524288) (by norm_num) hx5
  have hc5 : (-340941517/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29745801/5000000000) := cos_encl2 _ (1629/1024) (isub (-340941517/10000000000) (-29745801/5000000000) (imul_py (-50056619/2500000000) (-200206643/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-140715041/10000000000) (140715041/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4997093489/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (250020333/250000000) := sin_encl2 _ (1629/1024) (iadd (4997093489/5000000000) (250020333/250000000) (imul_nn (9997005031/10000000000) (9997995267/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-2818053/10000000000) (2818053/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-28278789/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-24059403/10000000000) := imul_px (-28278789/2000000000) (-24059403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4041817111/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4147498543/10000000000) := imul_nn (4041817111/10000000000) (4147498543/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (920135981/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9447084193/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1095063079/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3597821231/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (230079/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (234177/131072) := imul_nn (230079/131072) (234177/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3627/2048) (2049/131072) (by norm_num) hx6
  have hc6 : (-2141855087/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-367040831/2000000000) := cos_encl2 _ (3627/2048) (isub (-2141855087/10000000000) (-367040831/2000000000) (imul_py (-994325559/5000000000) (-497102031/2500000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-153203969/10000000000) (153203969/10000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (976798337/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4915678277/5000000000) := sin_encl2 _ (3627/2048) (iadd (976798337/1000000000) (4915678277/5000000000) (imul_nn (612441951/625000000) (2450067177/2500000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-15543923/5000000000) (15543923/5000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-200992007/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-669844721/10000000000) := imul_px (-200992007/2500000000) (-669844721/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (713057681/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (147612159/400000000) := imul_nn (713057681/2000000000) (147612159/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2199843949/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3644864733/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21086297669/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2167941013/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-8257896661/10000000000) (-7699453821/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (20657982247/10000000000) (10805830987/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-602976021/1250000000) (-2009534163/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3788138709/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9893139827/10000000000) := iadd (3788138709/5000000000) (9893139827/10000000000) (iadd (6200042793/5000000000) (13912208153/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (344825539/200000000) (9083686327/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2455870679/2500000000) (-922525523/1000000000) hM hI6 (by norm_num)
  have f3 := icmul (2139173043/1000000000) (442836477/200000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (432470833/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (329956247/500000000) := isub (432470833/1000000000) (329956247/500000000) (isub (1323326609/500000000) (2799085537/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3788138709/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (432470833/1000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (35/64) (9/16) (319/320) (3148753/8388608) (3788138709/5000000000) (432470833/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (77/80) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  rcases le_total t (627/640) with g1 | g1
  · 
    rcases le_total σ (35/64) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (35/64) with g3 | g3
    · 
      rcases le_total t (253/256) with g4 | g4
      · 
        exact bx2 σ t h1 g3 g1 g4
      · 
        exact bx3 σ t h1 g3 g4 h4
    · 
      exact bx4 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (77/80) ≤ |s.im| → |s.im| ≤ (319/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c24
end EM

#print axioms EM.RB_T110_c24.zeta_ne_zero_rect
