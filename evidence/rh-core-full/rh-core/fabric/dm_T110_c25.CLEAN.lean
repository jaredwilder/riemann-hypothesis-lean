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

namespace RB_T110_c25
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

theorem pt0 : ((3843955679/5000000000) ≤ Real.cos (1421/2048) ∧ Real.cos (1421/2048) ≤ (7687911359/10000000000)) ∧ ((3197499763/5000000000) ≤ Real.sin (1421/2048) ∧ Real.sin (1421/2048) ≤ (6394999527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((566886359/1250000000) ≤ Real.cos (2253/2048) ∧ Real.cos (2253/2048) ≤ (4535090873/10000000000)) ∧ ((8912516523/10000000000) ≤ Real.sin (2253/2048) ∧ Real.sin (2253/2048) ≤ (2228129131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((182079621/1000000000) ≤ Real.cos (1421/1024) ∧ Real.cos (1421/1024) ≤ (1820796211/10000000000)) ∧ ((9832837899/10000000000) ≤ Real.sin (1421/1024) ∧ Real.sin (1421/1024) ≤ (98328379/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-202603507/5000000000) ≤ Real.cos (825/512) ∧ Real.cos (825/512) ≤ (-405207013/10000000000)) ∧ ((9991786991/10000000000) ≤ Real.sin (825/512) ∧ Real.sin (825/512) ≤ (624486687/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-276627029/1250000000) ≤ Real.cos (1837/1024) ∧ Real.cos (1837/1024) ≤ (-2213016231/10000000000)) ∧ ((9752054099/10000000000) ≤ Real.sin (1837/1024) ∧ Real.sin (1837/1024) ≤ (97520541/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3685473233/10000000000) ≤ Real.cos (1995/1024) ∧ Real.cos (1995/1024) ≤ (-230342077/625000000)) ∧ ((9296089879/10000000000) ≤ Real.sin (1995/1024) ∧ Real.sin (1995/1024) ≤ (232402247/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4892546469/10000000000) ≤ Real.cos (533/256) ∧ Real.cos (533/256) ≤ (-1223136617/2500000000)) ∧ ((8721409809/10000000000) ≤ Real.sin (533/256) ∧ Real.sin (533/256) ≤ (872140981/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-5882642279/10000000000) ≤ Real.cos (4505/2048) ∧ Real.cos (4505/2048) ≤ (-2941321139/5000000000)) ∧ ((1617337563/2000000000) ≤ Real.sin (4505/2048) ∧ Real.sin (4505/2048) ≤ (1010835977/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1675316717/2500000000) ≤ Real.cos (4721/2048) ∧ Real.cos (4721/2048) ≤ (-6701266867/10000000000)) ∧ ((1855616851/2500000000) ≤ Real.sin (4721/2048) ∧ Real.sin (4721/2048) ≤ (1484493481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1475974199/2000000000) ≤ Real.cos (4917/2048) ∧ Real.cos (4917/2048) ≤ (-3689935497/5000000000)) ∧ ((6748148197/10000000000) ≤ Real.sin (4917/2048) ∧ Real.sin (4917/2048) ≤ (3374074099/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-3968892699/5000000000) ≤ Real.cos (5095/2048) ∧ Real.cos (5095/2048) ≤ (-7937785397/10000000000)) ∧ ((1520517243/2500000000) ≤ Real.sin (5095/2048) ∧ Real.sin (5095/2048) ≤ (6082068973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((7650308901/10000000000) ≤ Real.cos (1433/2048) ∧ Real.cos (1433/2048) ≤ (3825154451/5000000000)) ∧ ((6439935847/10000000000) ≤ Real.sin (1433/2048) ∧ Real.sin (1433/2048) ≤ (804991981/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((890442483/2000000000) ≤ Real.cos (71/64) ∧ Real.cos (71/64) ≤ (69565819/156250000)) ∧ ((8954205973/10000000000) ≤ Real.sin (71/64) ∧ Real.sin (71/64) ≤ (4477102987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((850316887/5000000000) ≤ Real.cos (2867/2048) ∧ Real.cos (2867/2048) ≤ (68025351/400000000)) ∧ ((9854331269/10000000000) ≤ Real.sin (2867/2048) ∧ Real.sin (2867/2048) ≤ (985433127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-541771351/10000000000) ≤ Real.cos (13/8) ∧ Real.cos (13/8) ≤ (-10835427/200000000)) ∧ ((1997062681/2000000000) ≤ Real.sin (13/8) ∧ Real.sin (13/8) ≤ (4992656703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-295046397/1250000000) ≤ Real.cos (3705/2048) ∧ Real.cos (3705/2048) ≤ (-94414847/400000000)) ∧ ((9717440399/10000000000) ≤ Real.sin (3705/2048) ∧ Real.sin (3705/2048) ≤ (24293601/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-3839287893/10000000000) ≤ Real.cos (503/256) ∧ Real.cos (503/256) ≤ (-959821973/2500000000)) ∧ ((1154203381/1250000000) ≤ Real.sin (503/256) ∧ Real.sin (503/256) ≤ (9233627049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-3017780461/5000000000) ≤ Real.cos (71/32) ∧ Real.cos (71/32) ≤ (-6035560921/10000000000)) ∧ ((39866027/50000000) ≤ Real.sin (71/32) ∧ Real.sin (71/32) ≤ (7973205401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-3424254217/5000000000) ≤ Real.cos (2381/1024) ∧ Real.cos (2381/1024) ≤ (-6848508433/10000000000)) ∧ ((7286832799/10000000000) ≤ Real.sin (2381/1024) ∧ Real.sin (2381/1024) ≤ (9108541/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-751669923/1000000000) ≤ Real.cos (4959/2048) ∧ Real.cos (4959/2048) ≤ (-7516699229/10000000000)) ∧ ((6595394809/10000000000) ≤ Real.sin (4959/2048) ∧ Real.sin (4959/2048) ≤ (659539481/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-8066612911/10000000000) ≤ Real.cos (5139/2048) ∧ Real.cos (5139/2048) ≤ (-806661291/1000000000)) ∧ ((369383757/625000000) ≤ Real.sin (5139/2048) ∧ Real.sin (5139/2048) ≤ (5910140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4442905659/5000000000) ≤ Real.cos (2729/1024) ∧ Real.cos (2729/1024) ≤ (-8885811317/10000000000)) ∧ ((4587194919/10000000000) ≤ Real.sin (2729/1024) ∧ Real.sin (2729/1024) ≤ (114679873/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9182263407/10000000000) ≤ Real.cos (175/64) ∧ Real.cos (175/64) ≤ (-4591131703/5000000000)) ∧ ((792112081/2000000000) ≤ Real.sin (175/64) ∧ Real.sin (175/64) ≤ (1980280203/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4710784477/5000000000) ≤ Real.cos (2867/1024) ∧ Real.cos (2867/1024) ≤ (-9421568953/10000000000)) ∧ ((670344343/2000000000) ≤ Real.sin (2867/1024) ∧ Real.sin (2867/1024) ≤ (837930429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9752083673/10000000000) ≤ Real.cos (5977/2048) ∧ Real.cos (5977/2048) ≤ (-1219010459/1250000000)) ∧ ((221288591/1000000000) ≤ Real.sin (5977/2048) ∧ Real.sin (5977/2048) ≤ (2212885911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1232307663/1250000000) ≤ Real.cos (6089/2048) ∧ Real.cos (6089/2048) ≤ (-9858461303/10000000000)) ∧ ((1676526389/10000000000) ≤ Real.sin (6089/2048) ∧ Real.sin (6089/2048) ≤ (167652639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9931994079/10000000000) ≤ Real.cos (6195/2048) ∧ Real.cos (6195/2048) ≤ (-4965997039/5000000000)) ∧ ((582128343/5000000000) ≤ Real.sin (6195/2048) ∧ Real.sin (6195/2048) ≤ (1164256687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 65 128 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 64 128 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-997731237/1000000000) ≤ Real.cos (787/256) ∧ Real.cos (787/256) ≤ (-9977312369/10000000000)) ∧ ((1051921/15625000) ≤ Real.sin (787/256) ∧ Real.sin (787/256) ≤ (673229441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 65 128 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 64 128 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (319/320) ≤ t) (h4 : t ≤ (1287/1280)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (1287/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (724311/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (730793/1048576) := imul_nn (724311/1048576) (730793/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1421/2048) (3241/1048576) (by norm_num) hx2
  have hc2 : (1917027149/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3853838699/5000000000) := cos_encl2 _ (1421/2048) (isub (1917027149/2500000000) (3853838699/5000000000) (imul_nn (1537574927/2000000000) (7687911359/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19766039/10000000000) (19766039/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1592801683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6418761773/10000000000) := sin_encl2 _ (1421/2048) (iadd (1592801683/2500000000) (6418761773/10000000000) (imul_nn (3197484489/5000000000) (6394999527/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881123/5000000000) (11881123/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (539288753/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5450152241/10000000000) := imul_nn (539288753/1000000000) (5450152241/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (224039611/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4538751047/10000000000) := imul_nn (224039611/500000000) (4538751047/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1539288753/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15450152241/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (224039611/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4538751047/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (574189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (579347/524288) := imul_nn (574189/524288) (579347/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2253/2048) (2579/524288) (by norm_num) hx3
  have hc3 : (449119487/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4578932007/10000000000) := cos_encl2 _ (2253/2048) (isub (449119487/1000000000) (4578932007/10000000000) (imul_nn (1133759001/2500000000) (4535090873/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-21920567/5000000000) (21920567/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1778020069/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8934824873/10000000000) := sin_encl2 _ (2253/2048) (iadd (1778020069/2000000000) (8934824873/10000000000) (imul_nn (4456204347/5000000000) (2228129131/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22308349/10000000000) (22308349/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (642707959/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2643648399/10000000000) := imul_nn (642707959/2500000000) (2643648399/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1017767149/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5158525051/10000000000) := imul_nn (1017767149/2000000000) (5158525051/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8981859683/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (56543127/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1913925593/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4848638049/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1448623/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1461585/1048576) := imul_nn (1448623/1048576) (1461585/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1421/1024) (6481/1048576) (by norm_num) hx4
  have hc4 : (1759986987/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376314131/2000000000) := cos_encl2 _ (1421/1024) (isub (1759986987/10000000000) (376314131/2000000000) (imul_nn (1820761431/10000000000) (1820796211/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-15193611/2500000000) (15193611/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9821396171/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9844091811/10000000000) := sin_encl2 _ (1421/1024) (iadd (9821396171/10000000000) (9844091811/10000000000) (imul_nn (4916325041/5000000000) (98328379/100000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11253911/10000000000) (11253911/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (435257001/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (58799097/625000000) := imul_nn (435257001/5000000000) (58799097/625000000) hp4 hc4 (by norm_num)
  have hi4 : (1214449731/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (123051177/250000000) := imul_nn (1214449731/2500000000) (123051177/250000000) hp4 hs4 (by norm_num)
  have hS4 : (2354279171/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1189661637/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14427426889/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7309661589/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (210293/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (212107/131072) := imul_nn (210293/131072) (212107/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (825/512) (907/131072) (by norm_num) hx5
  have hc5 : (-47434879/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-67211107/2000000000) := cos_encl2 _ (825/512) (isub (-47434879/1000000000) (-67211107/2000000000) (imul_py (-202603507/5000000000) (-405197311/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4321361/625000000) (4321361/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2497185947/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9994590969/10000000000) := sin_encl2 _ (825/512) (iadd (2497185947/2500000000) (9994590969/10000000000) (imul_nn (1998309553/2000000000) (624486687/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2803977/10000000000) (2803977/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-212135311/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-29682141/2000000000) := imul_px (-212135311/10000000000) (-29682141/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1102821081/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4469718697/10000000000) := imul_nn (1102821081/2500000000) (4469718697/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18622098057/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18886175487/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18838711213/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (30542467/16000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (472313/262144) := imul_nn (468231/262144) (472313/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1837/1024) (2041/262144) (by norm_num) hx6
  have hc6 : (-2288943747/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-53425541/250000000) := cos_encl2 _ (1837/1024) (isub (-2288943747/10000000000) (-53425541/250000000) (imul_py (-276627029/1250000000) (-442589831/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15185503/2000000000) (15185503/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1216816053/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2442321049/2500000000) := sin_encl2 _ (1837/1024) (iadd (1216816053/1250000000) (2442321049/2500000000) (imul_nn (243793963/250000000) (97520541/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1076881/625000000) (1076881/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-934457679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-860307699/10000000000) := imul_px (-934457679/10000000000) (-860307699/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3918860529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1994147441/5000000000) := imul_nn (3918860529/10000000000) (1994147441/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (8843820189/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4506466947/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11378785871/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23077336757/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1017029/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1025851/524288) := imul_nn (1017029/524288) (1025851/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1995/1024) (4411/524288) (by norm_num) hx7
  have hc7 : (-940921041/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-450891483/1250000000) := cos_encl2 _ (1995/1024) (isub (-940921041/2500000000) (-450891483/1250000000) (imul_py (-3685473233/10000000000) (-737068559/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-78210931/10000000000) (78210931/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (370590153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9327096927/10000000000) := sin_encl2 _ (1995/1024) (iadd (370590153/400000000) (9327096927/10000000000) (imul_nn (1161970109/1250000000) (232402247/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-31007047/10000000000) (31007047/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-17781743/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-33569937/250000000) := imul_px (-17781743/125000000) (-33569937/250000000) hp7 hc7 (by norm_num)
  have hi7 : (3448914141/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3525312607/10000000000) := imul_nn (3448914141/10000000000) (3525312607/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (8132550469/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4170767577/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26206485883/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6650662341/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1086819/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1096349/524288) := imul_nn (1086819/524288) (1096349/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (533/256) (4765/524288) (by norm_num) hx8
  have hc8 : (-621476393/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-300817483/625000000) := cos_encl2 _ (533/256) (isub (-621476393/1250000000) (-300817483/625000000) (imul_py (-4892546469/10000000000) (-4892344403/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3170587/400000000) (3170587/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (433829181/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8765875799/10000000000) := sin_encl2 _ (533/256) (iadd (433829181/500000000) (8765875799/10000000000) (imul_nn (8721049609/10000000000) (872140981/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-44465989/10000000000) (44465989/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1757801399/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1674258303/10000000000) := imul_px (-1757801399/10000000000) (-1674258303/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (120728041/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (774801591/2500000000) := imul_nn (120728041/400000000) (774801591/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (14507299539/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3001762401/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7306171727/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1856365983/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2296563/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2316557/1048576) := imul_nn (2296563/1048576) (2316557/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4505/2048) (9997/1048576) (by norm_num) hx9
  have hc9 : (-186241869/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5805277397/10000000000) := cos_encl2 _ (4505/2048) (isub (-186241869/312500000) (-5805277397/10000000000) (imul_py (-5882642279/10000000000) (-2941187463/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-77097529/10000000000) (77097529/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2007558969/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1628554447/2000000000) := sin_encl2 _ (4505/2048) (iadd (2007558969/2500000000) (1628554447/2000000000) (imul_nn (1617264059/2000000000) (1010835977/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-56084419/10000000000) (56084419/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-496645221/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-951078839/5000000000) := imul_px (-496645221/2500000000) (-951078839/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2631187759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1357129353/5000000000) := imul_nn (2631187759/10000000000) (1357129353/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2504143731/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13106654327/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31855874667/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16208057217/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (300833/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (303455/131072) := imul_nn (300833/131072) (303455/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4721/2048) (1311/131072) (by norm_num) hx10
  have hc10 : (-6775507399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6626691129/10000000000) := cos_encl2 _ (4721/2048) (isub (-6775507399/10000000000) (-6626691129/10000000000) (imul_py (-1675316717/2500000000) (-335046583/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-74240531/10000000000) (74240531/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7355069137/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (748949439/1000000000) := sin_encl2 _ (4721/2048) (iadd (7355069137/10000000000) (748949439/1000000000) (imul_nn (3711048061/5000000000) (1484493481/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-13405397/2000000000) (13405397/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-535651141/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2058183003/10000000000) := imul_px (-535651141/2500000000) (-2058183003/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2284409819/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (118419359/500000000) := imul_nn (2284409819/10000000000) (118419359/500000000) hp10 hs10 (by norm_num)
  have hS10 : (10378114091/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2762117831/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (17070142243/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (17392250807/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1253259/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1264245/524288) := imul_nn (1253259/524288) (1264245/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (4917/2048) (5493/524288) (by norm_num) hx11
  have hc11 : (-745057179/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3654382579/5000000000) := cos_encl2 _ (4917/2048) (isub (-745057179/1000000000) (-3654382579/5000000000) (imul_py (-1475974199/2000000000) (-7379465953/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14140159/2000000000) (14140159/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (104225913/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3412733797/5000000000) := sin_encl2 _ (4917/2048) (iadd (104225913/156250000) (3412733797/5000000000) (imul_nn (1686944457/2500000000) (3374074099/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19329849/2500000000) (19329849/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2246432827/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2162775911/10000000000) := imul_px (-2246432827/10000000000) (-2162775911/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1973891143/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (257244593/1250000000) := imul_nn (1973891143/10000000000) (257244593/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (508230079/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8885695413/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (36114175629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (18421229179/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2597417/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2619863/1048576) := imul_nn (2597417/1048576) (2619863/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5095/2048) (11223/1048576) (by norm_num) hx12
  have hc12 : (-8002882311/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7872233823/10000000000) := cos_encl2 _ (5095/2048) (isub (-8002882311/10000000000) (-7872233823/10000000000) (imul_py (-3968892699/5000000000) (-496083171/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-65096913/10000000000) (65096913/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1499190449/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (308351389/500000000) := sin_encl2 _ (5095/2048) (iadd (1499190449/2500000000) (308351389/500000000) (imul_nn (6081720603/10000000000) (6082068973/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-84958807/10000000000) (84958807/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1155117259/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2228825131/10000000000) := imul_px (-1155117259/5000000000) (-2228825131/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (106114523/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (890134323/5000000000) := imul_nn (106114523/625000000) (890134323/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2910723373/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3328435141/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (37812007997/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9655681751/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-3328435141/10000000000) (-71631083/250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (1177932671/312500000) (38833945043/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3465351777/1250000000) (-6686475393/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1328519223/2000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (9222800151/10000000000) := iadd (1328519223/2000000000) (9222800151/10000000000) (iadd (34365410331/10000000000) (35968701723/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1450813681/2500000000) (3346637521/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9655681751/5000000000) (-9305298843/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (318343569/156250000) (2670402969/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1525314329/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (351915633/625000000) := isub (1525314329/5000000000) (351915633/625000000) (isub (2441385241/1000000000) (1625289909/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1328519223/2000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1525314329/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (1/2) (65/128) (1287/1280) (151349/524288) (1328519223/2000000000) (1525314329/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (319/320) ≤ t) (h4 : t ≤ (1287/1280)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (1287/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (724311/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (730793/1048576) := imul_nn (724311/1048576) (730793/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1421/2048) (3241/1048576) (by norm_num) hx2
  have hc2 : (1917027149/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3853838699/5000000000) := cos_encl2 _ (1421/2048) (isub (1917027149/2500000000) (3853838699/5000000000) (imul_nn (1537574927/2000000000) (7687911359/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19766039/10000000000) (19766039/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1592801683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6418761773/10000000000) := sin_encl2 _ (1421/2048) (iadd (1592801683/2500000000) (6418761773/10000000000) (imul_nn (3197484489/5000000000) (6394999527/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881123/5000000000) (11881123/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2681881539/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1084143617/2000000000) := imul_nn (2681881539/5000000000) (1084143617/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2228296783/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (564279877/1250000000) := imul_nn (2228296783/5000000000) (564279877/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7681881539/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3084143617/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2228296783/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (564279877/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (574189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (579347/524288) := imul_nn (574189/524288) (579347/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2253/2048) (2579/524288) (by norm_num) hx3
  have hc3 : (449119487/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4578932007/10000000000) := cos_encl2 _ (2253/2048) (isub (449119487/1000000000) (4578932007/10000000000) (imul_nn (1133759001/2500000000) (4535090873/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-21920567/5000000000) (21920567/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1778020069/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8934824873/10000000000) := sin_encl2 _ (2253/2048) (iadd (1778020069/2000000000) (8934824873/10000000000) (imul_nn (4456204347/5000000000) (2228129131/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22308349/10000000000) (22308349/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (637215237/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2621055343/10000000000) := imul_nn (637215237/2500000000) (2621055343/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5045345449/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1022887889/2000000000) := imul_nn (5045345449/10000000000) (1022887889/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8956312013/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4510443357/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1900387803/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9628678461/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (1448623/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1461585/1048576) := imul_nn (1448623/1048576) (1461585/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1421/1024) (6481/1048576) (by norm_num) hx4
  have hc4 : (1759986987/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376314131/2000000000) := cos_encl2 _ (1421/1024) (isub (1759986987/10000000000) (376314131/2000000000) (imul_nn (1820761431/10000000000) (1820796211/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-15193611/2500000000) (15193611/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9821396171/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9844091811/10000000000) := sin_encl2 _ (1421/1024) (iadd (9821396171/10000000000) (9844091811/10000000000) (imul_nn (4916325041/5000000000) (98328379/100000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11253911/10000000000) (11253911/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (107642099/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (465325767/5000000000) := imul_nn (107642099/1250000000) (465325767/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (480547053/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2434513719/5000000000) := imul_nn (480547053/1000000000) (2434513719/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9386880409/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9486212481/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2861481909/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14497705899/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (210293/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (212107/131072) := imul_nn (210293/131072) (212107/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (825/512) (907/131072) (by norm_num) hx5
  have hc5 : (-47434879/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-67211107/2000000000) := cos_encl2 _ (825/512) (isub (-47434879/1000000000) (-67211107/2000000000) (imul_py (-202603507/5000000000) (-405197311/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4321361/625000000) (4321361/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2497185947/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9994590969/10000000000) := sin_encl2 _ (825/512) (iadd (2497185947/2500000000) (9994590969/10000000000) (imul_nn (1998309553/2000000000) (624486687/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2803977/10000000000) (2803977/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-5237117/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-9159769/625000000) := imul_px (-5237117/250000000) (-9159769/625000000) hp5 hc5 (by norm_num)
  have hi5 : (4356165053/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (8620839/19531250) := imul_nn (4356165053/10000000000) (8620839/19531250) hp5 hs5 (by norm_num)
  have hS5 : (9282138069/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9412934329/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9331787299/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18911575467/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (472313/262144) := imul_nn (468231/262144) (472313/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1837/1024) (2041/262144) (by norm_num) hx6
  have hc6 : (-2288943747/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-53425541/250000000) := cos_encl2 _ (1837/1024) (isub (-2288943747/10000000000) (-53425541/250000000) (imul_py (-276627029/1250000000) (-442589831/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15185503/2000000000) (15185503/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1216816053/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2442321049/2500000000) := sin_encl2 _ (1837/1024) (iadd (1216816053/1250000000) (2442321049/2500000000) (imul_nn (243793963/250000000) (97520541/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1076881/625000000) (1076881/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-184293631/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-212087241/2500000000) := imul_px (-184293631/2000000000) (-212087241/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1932193141/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (786571037/2000000000) := imul_nn (1932193141/5000000000) (786571037/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (17642807983/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8988759847/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (281599511/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5711107663/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (1017029/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1025851/524288) := imul_nn (1017029/524288) (1025851/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1995/1024) (4411/524288) (by norm_num) hx7
  have hc7 : (-940921041/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-450891483/1250000000) := cos_encl2 _ (1995/1024) (isub (-940921041/2500000000) (-450891483/1250000000) (imul_py (-3685473233/10000000000) (-737068559/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-78210931/10000000000) (78210931/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (370590153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9327096927/10000000000) := sin_encl2 _ (1995/1024) (iadd (370590153/400000000) (9327096927/10000000000) (imul_nn (1161970109/1250000000) (232402247/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-31007047/10000000000) (31007047/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1401077047/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-661269037/5000000000) := imul_px (-1401077047/10000000000) (-661269037/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (169843939/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1736062439/5000000000) := imul_nn (169843939/500000000) (1736062439/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2030216367/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (832749081/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1296241983/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2631655553/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (1086819/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1096349/524288) := imul_nn (1086819/524288) (1096349/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (533/256) (4765/524288) (by norm_num) hx8
  have hc8 : (-621476393/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-300817483/625000000) := cos_encl2 _ (533/256) (isub (-621476393/1250000000) (-300817483/625000000) (imul_py (-4892546469/10000000000) (-4892344403/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3170587/400000000) (3170587/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (433829181/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8765875799/10000000000) := sin_encl2 _ (533/256) (iadd (433829181/500000000) (8765875799/10000000000) (imul_nn (8721049609/10000000000) (872140981/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-44465989/10000000000) (44465989/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1729475449/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1647278781/10000000000) := imul_px (-1729475449/10000000000) (-1647278781/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (296956479/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (762316113/2500000000) := imul_nn (296956479/1000000000) (762316113/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (14512255487/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15007702839/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (577888089/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14682909991/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (2296563/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2316557/1048576) := imul_nn (2296563/1048576) (2316557/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4505/2048) (9997/1048576) (by norm_num) hx9
  have hc9 : (-186241869/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5805277397/10000000000) := cos_encl2 _ (4505/2048) (isub (-186241869/312500000) (-5805277397/10000000000) (imul_py (-5882642279/10000000000) (-2941187463/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-77097529/10000000000) (77097529/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2007558969/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1628554447/2000000000) := sin_encl2 _ (4505/2048) (iadd (2007558969/2500000000) (1628554447/2000000000) (imul_nn (1617264059/2000000000) (1010835977/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-56084419/10000000000) (56084419/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1952770621/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-467446063/2500000000) := imul_px (-1952770621/10000000000) (-467446063/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (129320337/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (133403193/500000000) := imul_nn (129320337/500000000) (133403193/500000000) hp9 hs9 (by norm_num)
  have hS9 : (6279742433/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13137918587/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3148081119/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16016941921/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1293263861/2000000000) (-6083500481/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (6276486731/2000000000) (6441813829/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-17574935589/10000000000) (-4207014567/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7341178761/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (2324377599/2500000000) := iadd (7341178761/10000000000) (2324377599/2500000000) (iadd (498322287/200000000) (3265696083/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (500809459/400000000) (660488329/500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3941669301/2500000000) (-95303237/62500000) hM hI9 (by norm_num)
  have f3 := icmul (1163883033/500000000) (1200628737/500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (751235931/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (1424695781/2500000000) := isub (751235931/2000000000) (1424695781/2500000000) (isub (5553750879/2000000000) (3622055473/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7341178761/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (751235931/2000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (65/128) (33/64) (1287/1280) (5497229/16777216) (7341178761/10000000000) (751235931/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1287/1280) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/1280) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (730353/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (730353/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1433/2048) (3343/1048576) (by norm_num) hx2
  have hc2 : (7629738647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1917710069/2500000000) := cos_encl2 _ (1433/2048) (isub (7629738647/10000000000) (1917710069/2500000000) (imul_nn (7650270021/10000000000) (3825154451/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-10265687/5000000000) (10265687/5000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6415512913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464326053/10000000000) := sin_encl2 _ (1433/2048) (iadd (6415512913/10000000000) (6464326053/10000000000) (imul_nn (3219951559/5000000000) (804991981/1250000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-4878041/2000000000) (4878041/2000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5365902411/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (678013057/1250000000) := imul_nn (5365902411/10000000000) (678013057/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2255976109/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2285484933/5000000000) := imul_nn (2255976109/5000000000) (2285484933/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15365902411/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1928013057/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2255976109/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2285484933/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (579139/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (584125/524288) := imul_nn (579139/524288) (584125/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (71/64) (2493/524288) (by norm_num) hx3
  have hc3 : (1102396163/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2247394923/5000000000) := cos_encl2 _ (71/64) (isub (1102396163/2500000000) (2247394923/5000000000) (imul_nn (2226081041/5000000000) (69565819/156250000) pt50.1 hd3.1 (by norm_num)) (imul_px (-4257743/1000000000) (4257743/1000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (558308399/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4487688167/5000000000) := sin_encl2 _ (71/64) (iadd (558308399/625000000) (4487688167/5000000000) (imul_nn (1119263093/1250000000) (4477102987/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-529259/250000000) (529259/250000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2524116841/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (519013777/2000000000) := imul_nn (2524116841/10000000000) (519013777/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1022670927/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1036387491/2000000000) := imul_nn (1022670927/2000000000) (1036387491/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4472504813/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18019173341/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9625306853/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9752907321/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (91349/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92139/65536) := imul_nn (91349/65536) (92139/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2867/2048) (395/65536) (by norm_num) hx4
  have hc4 : (410302161/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (352005603/2000000000) := cos_encl2 _ (2867/2048) (isub (410302161/2500000000) (352005603/2000000000) (imul_nn (425150721/2500000000) (68025351/400000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-185607/31250000) (185607/31250000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (492195109/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9864581367/10000000000) := sin_encl2 _ (2867/2048) (iadd (492195109/500000000) (9864581367/10000000000) (imul_nn (9854152277/10000000000) (985433127/1000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-10250097/10000000000) (10250097/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (101470573/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (440007109/5000000000) := imul_nn (101470573/1250000000) (440007109/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4868930709/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (246614593/500000000) := imul_nn (4868930709/10000000000) (246614593/500000000) hp4 hs4 (by norm_num)
  have hS4 : (4675445959/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18899187559/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7247118781/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14685199181/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1696521/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1696521/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13/8) (7415/1048576) (by norm_num) hx5
  have hc5 : (-306191223/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-471146709/10000000000) := cos_encl2 _ (13/8) (isub (-306191223/5000000000) (-471146709/10000000000) (imul_py (-541771351/10000000000) (-135439451/2500000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-14122219/2000000000) (14122219/2000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499457227/500000000) := sin_encl2 _ (13/8) (iadd (9981232607/10000000000) (499457227/500000000) (imul_nn (9985063741/10000000000) (4992656703/5000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1915567/5000000000) (1915567/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-136932931/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-208070417/10000000000) := imul_px (-136932931/5000000000) (-208070417/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2203983597/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4467282979/10000000000) := imul_nn (2203983597/5000000000) (4467282979/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9213958987/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9345558571/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4725551189/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (239406027/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1888703/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1905217/1048576) := imul_nn (1888703/1048576) (1905217/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3705/2048) (8257/1048576) (by norm_num) hx6
  have hc6 : (-609222763/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1141889059/5000000000) := cos_encl2 _ (3705/2048) (isub (-609222763/2500000000) (-1141889059/5000000000) (imul_py (-295046397/1250000000) (-1180148997/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-19129969/2500000000) (19129969/2500000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2424638101/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9736027117/10000000000) := sin_encl2 _ (3705/2048) (iadd (2424638101/2500000000) (9736027117/10000000000) (imul_nn (9717139121/10000000000) (24293601/25000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-18586717/10000000000) (18586717/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-994856933/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-114923491/1250000000) := imul_px (-994856933/10000000000) (-114923491/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3904377547/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (993679433/2500000000) := imul_nn (3904377547/10000000000) (993679433/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (17433061041/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8885864607/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22806582303/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5781799973/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2051447/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2051447/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (503/256) (8841/1048576) (by norm_num) hx7
  have hc7 : (-489642577/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3761298703/10000000000) := cos_encl2 _ (503/256) (isub (-489642577/1250000000) (-3761298703/10000000000) (imul_py (-3839287893/10000000000) (-1919575713/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-77852723/10000000000) (77852723/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9200928137/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4632998877/5000000000) := sin_encl2 _ (503/256) (iadd (9200928137/10000000000) (4632998877/5000000000) (imul_nn (4616649421/5000000000) (9233627049/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-6474141/2000000000) (6474141/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1480540549/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1400187909/10000000000) := imul_px (-1480540549/10000000000) (-1400187909/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1712577137/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1751109641/5000000000) := imul_nn (1712577137/5000000000) (1751109641/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3988130123/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3274308261/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26231736577/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13314709587/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (548021/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (552779/262144) := imul_nn (548021/262144) (552779/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1075/512) (2379/262144) (by norm_num) hx8
  have hc8 : (-2561722157/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4966525431/10000000000) := cos_encl2 _ (1075/512) (isub (-2561722157/5000000000) (-4966525431/10000000000) (imul_py (-4036071/8000000) (-1008976199/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-19588891/2500000000) (19588891/2500000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1717584901/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (347194003/400000000) := sin_encl2 _ (1075/512) (iadd (1717584901/2000000000) (347194003/400000000) (imul_nn (8633709517/10000000000) (8634065063/10000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-11446253/2500000000) (11446253/2500000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-905705921/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-17276353/100000000) := imul_px (-905705921/5000000000) (-17276353/100000000) hp8 hc8 (by norm_num)
  have hi8 : (2987360427/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (613758333/2000000000) := imul_nn (2987360427/10000000000) (613758333/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (282822173/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2928781201/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7304774251/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29698210839/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (579139/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (584125/262144) := imul_nn (579139/262144) (584125/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (71/32) (2493/262144) (by norm_num) hx9
  have hc9 : (-6111386427/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1191892497/2000000000) := cos_encl2 _ (71/32) (isub (-6111386427/10000000000) (-1191892497/2000000000) (imul_py (-3017780461/5000000000) (-603528799/1000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-15165101/2000000000) (15165101/2000000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (395772321/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8030603829/10000000000) := sin_encl2 _ (71/32) (iadd (395772321/500000000) (8030603829/10000000000) (imul_nn (498302803/625000000) (7973205401/10000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-14349607/2500000000) (14349607/2500000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2037129781/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1952677977/10000000000) := imul_px (-2037129781/10000000000) (-1952677977/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2593575837/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (133843461/500000000) := imul_nn (2593575837/10000000000) (133843461/500000000) hp9 hs9 (by norm_num)
  have hS9 : (12103978869/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3172807007/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31812672841/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32375080059/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2427639/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2448649/1048576) := imul_nn (2427639/1048576) (2448649/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2381/1024) (10505/1048576) (by norm_num) hx10
  have hc10 : (-3460755233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6775162717/10000000000) := cos_encl2 _ (2381/1024) (isub (-3460755233/5000000000) (-6775162717/10000000000) (imul_py (-3424254217/5000000000) (-6848164749/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-4562627/625000000) (4562627/625000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7217856373/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3677721773/5000000000) := sin_encl2 _ (2381/1024) (iadd (7217856373/10000000000) (3677721773/5000000000) (imul_nn (7286467119/10000000000) (9108541/12500000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-34305373/5000000000) (34305373/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2188774809/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2104296771/10000000000) := imul_px (-2188774809/10000000000) (-2104296771/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2241792927/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1162998281/5000000000) := imul_nn (2241792927/10000000000) (1162998281/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (495760203/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10586931257/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4256808221/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34701076621/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2528125/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2549891/1048576) := imul_nn (2528125/1048576) (2549891/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (4959/2048) (10883/1048576) (by norm_num) hx11
  have hc11 : (-3792575881/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3723920923/5000000000) := cos_encl2 _ (4959/2048) (isub (-3792575881/5000000000) (-3723920923/5000000000) (imul_py (-751669923/1000000000) (-3758147189/5000000000) pt58.1 hd11.1 (by norm_num)) (imul_px (-17113133/2500000000) (17113133/2500000000) pt58.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6517024979/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6673409411/10000000000) := sin_encl2 _ (4959/2048) (iadd (6517024979/10000000000) (6673409411/10000000000) (imul_nn (329751979/500000000) (659539481/1000000000) pt58.2 hd11.1 (by norm_num)) (imul_nx (-78014601/10000000000) (78014601/10000000000) pt58.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-285876279/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2203930839/10000000000) := imul_px (-285876279/1250000000) (-2203930839/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (964243913/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2012109459/10000000000) := imul_nn (964243913/5000000000) (2012109459/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1907048457/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4191500209/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17991476797/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (229457413/62500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1309931/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1321237/524288) := imul_nn (1309931/524288) (1321237/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5139/2048) (5653/524288) (by norm_num) hx12
  have hc12 : (-8130337471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-160048389/200000000) := cos_encl2 _ (5139/2048) (isub (-8130337471/10000000000) (-160048389/200000000) (imul_py (-8066612911/10000000000) (-806614401/1000000000) pt59.1 hd12.1 (by norm_num)) (imul_px (-796557/125000000) (796557/125000000) pt59.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5822820393/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1199423257/2000000000) := sin_encl2 _ (5139/2048) (iadd (5822820393/10000000000) (1199423257/2000000000) (imul_nn (1181959313/2000000000) (5910140113/10000000000) pt59.2 hd12.1 (by norm_num)) (imul_nx (-21744043/2500000000) (21744043/2500000000) pt59.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-586756919/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2265683919/10000000000) := imul_px (-586756919/2500000000) (-2265683919/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (103036577/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1731219393/10000000000) := imul_nn (103036577/625000000) (1731219393/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (660145769/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6117316499/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18815769413/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (38444405473/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (2703929/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2727367/1048576) := imul_nn (2703929/1048576) (2727367/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (663/256) (11719/1048576) (by norm_num) hx13
  have hc13 : (-8574673533/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8456976397/10000000000) := cos_encl2 _ (663/256) (isub (-8574673533/10000000000) (-8456976397/10000000000) (imul_py (-2129022723/2500000000) (-4257779519/5000000000) pt60.1 hd13.1 (by norm_num)) (imul_px (-58582641/10000000000) (58582641/10000000000) pt60.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2573134997/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1334237721/2500000000) := sin_encl2 _ (663/256) (iadd (2573134997/5000000000) (1334237721/2500000000) (imul_nn (5241446757/10000000000) (5241774121/10000000000) pt60.2 hd13.1 (by norm_num)) (imul_nx (-95176763/10000000000) (95176763/10000000000) pt60.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1189093911/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-57475207/250000000) := imul_px (-1189093911/5000000000) (-57475207/250000000) hp13 hc13 (by norm_num)
  have hi13 : (1399000869/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (740102323/5000000000) := imul_nn (1399000869/10000000000) (740102323/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (290297833/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3818308219/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7806107939/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (39924610119/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp64 rp65 h1 h2
  have hx14 : (2782385/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2806607/1048576) := imul_nn (2782385/1048576) (2806607/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2729/1024) (12111/1048576) (by norm_num) hx14
  have hc14 : (-8938793189/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2208059189/2500000000) := cos_encl2 _ (2729/1024) (isub (-8938793189/10000000000) (-2208059189/2500000000) (imul_py (-4442905659/5000000000) (-8885218627/10000000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-52981871/10000000000) (52981871/10000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1121064569/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2344912797/5000000000) := sin_encl2 _ (2729/1024) (iadd (1121064569/2500000000) (2344912797/5000000000) (imul_nn (91737779/200000000) (114679873/250000000) pt63.2 hd14.1 (by norm_num)) (imul_nx (-51315337/5000000000) (51315337/5000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2388994257/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2312343203/10000000000) := imul_px (-2388994257/10000000000) (-2312343203/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (587005559/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (156676161/1250000000) := imul_nn (587005559/5000000000) (156676161/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (513984073/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (188245627/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (40204550813/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (41178019407/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp67 rp68 h1 h2
  have hx15 : (2854871/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2879529/1048576) := imul_nn (2854871/1048576) (2879529/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (175/64) (12329/1048576) (by norm_num) hx15
  have hc15 : (-1845766217/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9135061017/10000000000) := cos_encl2 _ (175/64) (isub (-1845766217/2000000000) (-9135061017/10000000000) (imul_py (-9182263407/10000000000) (-1836325739/2000000000) pt66.1 hd15.1 (by norm_num)) (imul_px (-23283839/5000000000) (23283839/5000000000) pt66.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (770464591/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (508565511/1250000000) := sin_encl2 _ (175/64) (iadd (770464591/2000000000) (508565511/1250000000) (imul_nn (3960286637/10000000000) (1980280203/5000000000) pt66.2 hd15.1 (by norm_num)) (imul_nx (-53981841/5000000000) (53981841/5000000000) pt66.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2382875291/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2309283963/10000000000) := imul_px (-2382875291/10000000000) (-2309283963/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (973842167/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (525244499/5000000000) := imul_nn (973842167/10000000000) (525244499/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-934445609/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-803318947/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (2058919649/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8445701681/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp70 rp71 h1 h2
  have hx16 : (2923169/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2948447/1048576) := imul_nn (2923169/1048576) (2948447/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (2867/1024) (12639/1048576) (by norm_num) hx16
  have hc16 : (-4730984449/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1876096919/2000000000) := cos_encl2 _ (2867/1024) (isub (-4730984449/5000000000) (-1876096919/2000000000) (imul_py (-4710784477/5000000000) (-9420884539/10000000000) pt69.1 hd16.1 (by norm_num)) (imul_px (-5049993/1250000000) (5049993/1250000000) pt69.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (3237915449/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3465284501/10000000000) := sin_encl2 _ (2867/1024) (iadd (3237915449/10000000000) (3465284501/10000000000) (imul_nn (1675739117/5000000000) (837930429/2500000000) pt69.2 hd16.1 (by norm_num)) (imul_nx (-22712557/2000000000) (22712557/2000000000) pt69.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2365493353/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-57371713/250000000) := imul_px (-2365493353/10000000000) (-57371713/250000000) hp16 hc16 (by norm_num)
  have hi16 : (6337063/80000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (866321539/10000000000) := imul_nn (6337063/80000000) (866321539/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4234384571/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3098187467/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8394105171/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (5386853743/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp73 rp74 h1 h2
  have hx17 : (2986999/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3012617/1048576) := imul_nn (2986999/1048576) (3012617/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (5859/2048) (12809/1048576) (by norm_num) hx17
  have hc17 : (-4821159069/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9573907423/10000000000) := cos_encl2 _ (5859/2048) (isub (-4821159069/5000000000) (-9573907423/10000000000) (imul_py (-2402117807/2500000000) (-9607754333/10000000000) pt72.1 hd17.1 (by norm_num)) (imul_px (-3384691/1000000000) (3384691/1000000000) pt72.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (2653210511/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2888164001/10000000000) := sin_encl2 _ (5859/2048) (iadd (2653210511/10000000000) (2888164001/10000000000) (imul_nn (277058389/1000000000) (1385395311/5000000000) pt72.2 hd17.1 (by norm_num)) (imul_nx (-117373379/10000000000) (117373379/10000000000) pt72.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1169303527/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1135590211/5000000000) := imul_px (-1169303527/5000000000) (-1135590211/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (629410699/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (17512077/250000000) := imul_nn (629410699/10000000000) (17512077/250000000) hp17 hs17 (by norm_num)
  have hS17 : (-52583933/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-5369367889/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (21299968277/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (342150883/78125000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp76 rp77 h1 h2
  have hx18 : (3047053/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3073395/1048576) := imul_nn (3047053/1048576) (3073395/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (5977/2048) (13171/1048576) (by norm_num) hx18
  have hc18 : (-9779879389/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9723518639/10000000000) := cos_encl2 _ (5977/2048) (isub (-9779879389/10000000000) (-9723518639/10000000000) (imul_py (-9752083673/10000000000) (-1950262871/2000000000) pt75.1 hd18.1 (by norm_num)) (imul_px (-6948929/2500000000) (6948929/2500000000) pt75.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (418043387/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2335380317/10000000000) := sin_encl2 _ (5977/2048) (iadd (418043387/2000000000) (2335380317/10000000000) (imul_nn (2212711341/10000000000) (2212885911/10000000000) pt75.2 hd18.1 (by norm_num)) (imul_nx (-61247203/5000000000) (61247203/5000000000) pt75.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2305141/10000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2240681459/10000000000) := imul_px (-2305141/10000000) (-2240681459/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (481668263/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (110090947/2000000000) := imul_nn (481668263/10000000000) (110090947/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-71025061/80000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1902512337/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (43081604817/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (44345767759/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp79 rp80 h1 h2
  have hx19 : (1552125/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1565443/524288) := imul_nn (1552125/524288) (1565443/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6089/2048) (6659/524288) (by norm_num) hx19
  have hc19 : (-2469938731/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9836372517/10000000000) := cos_encl2 _ (6089/2048) (isub (-2469938731/2500000000) (-9836372517/10000000000) (imul_py (-1232307663/1250000000) (-9857666137/10000000000) pt78.1 hd19.1 (by norm_num)) (imul_px (-1064681/500000000) (1064681/500000000) pt78.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (310235701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (225217381/1250000000) := sin_encl2 _ (6089/2048) (iadd (310235701/2000000000) (225217381/1250000000) (imul_nn (1676391163/10000000000) (167652639/1000000000) pt78.2 hd19.1 (by norm_num)) (imul_nx (-62606329/5000000000) (62606329/5000000000) pt78.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-566643201/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-88211983/400000000) := imul_px (-566643201/2500000000) (-88211983/400000000) hp19 hc19 (by norm_num)
  have hi19 : (43471479/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (206673787/5000000000) := imul_nn (43471479/1250000000) (206673787/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-11144705429/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9815348923/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (43429376649/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (44759115333/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp82 rp83 h1 h2
  have hx20 : (3158253/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3185427/1048576) := imul_nn (3158253/1048576) (3185427/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6195/2048) (13587/1048576) (by norm_num) hx20
  have hc20 : (-497354001/500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-619754647/625000000) := cos_encl2 _ (6195/2048) (isub (-497354001/500000000) (-619754647/625000000) (imul_py (-9931994079/10000000000) (-9931160293/10000000000) pt81.1 hd20.1 (by norm_num)) (imul_px (-15085941/10000000000) (15085941/10000000000) pt81.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (1035464409/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (51718049/400000000) := sin_encl2 _ (6195/2048) (iadd (1035464409/10000000000) (51718049/400000000) (imul_nn (1164158947/10000000000) (1164256687/10000000000) pt81.2 hd20.1 (by norm_num)) (imul_nx (-64347269/5000000000) (64347269/5000000000) pt81.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1112118083/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-216600873/1000000000) := imul_px (-1112118083/5000000000) (-216600873/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (226180731/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (289112873/10000000000) := imul_nn (226180731/10000000000) (289112873/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2673788319/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11981357653/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2182777869/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (22524114103/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp85 rp86 h1 h2
  have hx21 : (3209797/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3237307/1048576) := imul_nn (3209797/1048576) (3237307/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (787/256) (13755/1048576) (by norm_num) hx21
  have hc21 : (-9986143653/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1993524531/2000000000) := cos_encl2 _ (787/256) (isub (-9986143653/10000000000) (-1993524531/2000000000) (imul_py (-997731237/1000000000) (-4988226969/5000000000) pt84.1 hd21.1 (by norm_num)) (imul_px (-8831283/10000000000) (8831283/10000000000) pt84.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (21691649/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (201027433/2500000000) := sin_encl2 _ (787/256) (iadd (21691649/400000000) (201027433/2500000000) (imul_nn (168292879/2500000000) (673229441/10000000000) pt84.2 hd21.1 (by norm_num)) (imul_nx (-130880291/10000000000) (130880291/10000000000) pt84.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2179156581/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1061993239/5000000000) := imul_px (-2179156581/10000000000) (-1061993239/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (57778031/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (175471241/10000000000) := imul_nn (57778031/5000000000) (175471241/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-121469517/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-14105344131/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (21885556721/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (45223699447/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (433904629/625000000) (121469517/156250000) hM hS21 (by norm_num)
  have e2 := imul_nn (22005243359/5000000000) (45859657721/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-45762288201/10000000000) (-22301858019/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (5190672581/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (9029990771/10000000000) := iadd (5190672581/10000000000) (9029990771/10000000000) (iadd (25476480391/5000000000) (53633706809/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15766743307/10000000000) (-14182482731/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-5652962431/2500000000) (-21543594897/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (1213338651/5000000000) (3684896061/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (2091955529/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (6002689691/10000000000) := isub (2091955529/10000000000) (6002689691/10000000000) (isub (577685159/1000000000) (8429366993/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5190672581/10000000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2091955529/10000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (1/2) (65/128) (649/640) (3661091/16777216) (5190672581/10000000000) (2091955529/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1287/1280) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/1280) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (730353/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (730353/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1433/2048) (3343/1048576) (by norm_num) hx2
  have hc2 : (7629738647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1917710069/2500000000) := cos_encl2 _ (1433/2048) (isub (7629738647/10000000000) (1917710069/2500000000) (imul_nn (7650270021/10000000000) (3825154451/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-10265687/5000000000) (10265687/5000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6415512913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464326053/10000000000) := sin_encl2 _ (1433/2048) (iadd (6415512913/10000000000) (6464326053/10000000000) (imul_nn (3219951559/5000000000) (804991981/1250000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-4878041/2000000000) (4878041/2000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2668461847/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2697405487/5000000000) := imul_nn (2668461847/5000000000) (2697405487/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1121896321/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4546283833/10000000000) := imul_nn (1121896321/2500000000) (4546283833/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7668461847/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7697405487/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1121896321/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4546283833/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (579139/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (584125/524288) := imul_nn (579139/524288) (584125/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (71/64) (2493/524288) (by norm_num) hx3
  have hc3 : (1102396163/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2247394923/5000000000) := cos_encl2 _ (71/64) (isub (1102396163/2500000000) (2247394923/5000000000) (imul_nn (2226081041/5000000000) (69565819/156250000) pt50.1 hd3.1 (by norm_num)) (imul_px (-4257743/1000000000) (4257743/1000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (558308399/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4487688167/5000000000) := sin_encl2 _ (71/64) (iadd (558308399/625000000) (4487688167/5000000000) (imul_nn (1119263093/1250000000) (4477102987/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-529259/250000000) (529259/250000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (250254519/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1286445499/5000000000) := imul_nn (250254519/1000000000) (1286445499/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1013930959/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2568825881/5000000000) := imul_nn (1013930959/2000000000) (2568825881/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4459867221/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4491925493/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9557240079/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1936787119/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (91349/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92139/65536) := imul_nn (91349/65536) (92139/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2867/2048) (395/65536) (by norm_num) hx4
  have hc4 : (410302161/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (352005603/2000000000) := cos_encl2 _ (2867/2048) (isub (410302161/2500000000) (352005603/2000000000) (imul_nn (425150721/2500000000) (68025351/400000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-185607/31250000) (185607/31250000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (492195109/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9864581367/10000000000) := sin_encl2 _ (2867/2048) (iadd (492195109/500000000) (9864581367/10000000000) (imul_nn (9854152277/10000000000) (985433127/1000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-10250097/10000000000) (10250097/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (32120809/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (870534821/10000000000) := imul_nn (32120809/400000000) (870534821/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2408241201/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4879161863/10000000000) := imul_nn (2408241201/5000000000) (4879161863/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18642489109/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18838236793/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14373722481/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7281548729/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (1696521/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1696521/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13/8) (7415/1048576) (by norm_num) hx5
  have hc5 : (-306191223/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-471146709/10000000000) := cos_encl2 _ (13/8) (isub (-306191223/5000000000) (-471146709/10000000000) (imul_py (-541771351/10000000000) (-135439451/2500000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-14122219/2000000000) (14122219/2000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499457227/500000000) := sin_encl2 _ (13/8) (iadd (9981232607/10000000000) (499457227/500000000) (imul_nn (9985063741/10000000000) (4992656703/5000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1915567/5000000000) (1915567/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-270443909/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-51367641/2500000000) := imul_px (-270443909/10000000000) (-51367641/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4352889371/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1102866071/2500000000) := imul_nn (4352889371/10000000000) (1102866071/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (45930113/25000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18632766229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4681652963/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9487280871/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (1888703/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1905217/1048576) := imul_nn (1888703/1048576) (1905217/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3705/2048) (8257/1048576) (by norm_num) hx6
  have hc6 : (-609222763/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1141889059/5000000000) := cos_encl2 _ (3705/2048) (isub (-609222763/2500000000) (-1141889059/5000000000) (imul_py (-295046397/1250000000) (-1180148997/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-19129969/2500000000) (19129969/2500000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2424638101/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9736027117/10000000000) := sin_encl2 _ (3705/2048) (iadd (2424638101/2500000000) (9736027117/10000000000) (imul_nn (9717139121/10000000000) (24293601/25000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-18586717/10000000000) (18586717/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-61314239/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-906607947/10000000000) := imul_px (-61314239/625000000) (-906607947/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3850104621/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (783893353/2000000000) := imul_nn (3850104621/10000000000) (783893353/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (543469293/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8863079141/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22576716473/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22894028507/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (2051447/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2051447/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (503/256) (8841/1048576) (by norm_num) hx7
  have hc7 : (-489642577/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3761298703/10000000000) := cos_encl2 _ (503/256) (isub (-489642577/1250000000) (-3761298703/10000000000) (imul_py (-3839287893/10000000000) (-1919575713/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-77852723/10000000000) (77852723/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9200928137/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4632998877/5000000000) := sin_encl2 _ (503/256) (iadd (9200928137/10000000000) (4632998877/5000000000) (imul_nn (4616649421/5000000000) (9233627049/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-6474141/2000000000) (6474141/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-22784423/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1379062627/10000000000) := imul_px (-22784423/156250000) (-1379062627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3373477389/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3449379971/10000000000) := imul_nn (3373477389/10000000000) (3449379971/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (497900447/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3269419131/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12975096931/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13171704239/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (548021/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (552779/262144) := imul_nn (548021/262144) (552779/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1075/512) (2379/262144) (by norm_num) hx8
  have hc8 : (-2561722157/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4966525431/10000000000) := cos_encl2 _ (1075/512) (isub (-2561722157/5000000000) (-4966525431/10000000000) (imul_py (-4036071/8000000) (-1008976199/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-19588891/2500000000) (19588891/2500000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1717584901/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (347194003/400000000) := sin_encl2 _ (1075/512) (iadd (1717584901/2000000000) (347194003/400000000) (imul_nn (8633709517/10000000000) (8634065063/10000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-11446253/2500000000) (11446253/2500000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1782221991/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-424948911/2500000000) := imul_px (-1782221991/10000000000) (-424948911/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1469610583/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3019339869/10000000000) := imul_nn (1469610583/5000000000) (3019339869/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (14150592313/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14647300011/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7222353757/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29362748347/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (579139/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (584125/262144) := imul_nn (579139/262144) (584125/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (71/32) (2493/262144) (by norm_num) hx9
  have hc9 : (-6111386427/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1191892497/2000000000) := cos_encl2 _ (71/32) (isub (-6111386427/10000000000) (-1191892497/2000000000) (imul_py (-3017780461/5000000000) (-603528799/1000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-15165101/2000000000) (15165101/2000000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (395772321/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8030603829/10000000000) := sin_encl2 _ (71/32) (iadd (395772321/500000000) (8030603829/10000000000) (imul_nn (498302803/625000000) (7973205401/10000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-14349607/2500000000) (14349607/2500000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-200245921/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-191944473/1000000000) := imul_px (-200245921/1000000000) (-191944473/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1274717473/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2631310717/10000000000) := imul_nn (1274717473/5000000000) (2631310717/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (12148133103/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (12727855281/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15719424987/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3999257383/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp87 rp88 h1 h2
  have hx10 : (2427639/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2448649/1048576) := imul_nn (2427639/1048576) (2448649/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2381/1024) (10505/1048576) (by norm_num) hx10
  have hc10 : (-3460755233/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6775162717/10000000000) := cos_encl2 _ (2381/1024) (isub (-3460755233/5000000000) (-6775162717/10000000000) (imul_py (-3424254217/5000000000) (-6848164749/10000000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-4562627/625000000) (4562627/625000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7217856373/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3677721773/5000000000) := sin_encl2 _ (2381/1024) (iadd (7217856373/10000000000) (3677721773/5000000000) (imul_nn (7286467119/10000000000) (9108541/12500000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-34305373/5000000000) (34305373/5000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-3358989/15625000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-103339063/500000000) := imul_px (-3358989/15625000) (-103339063/500000000) hp10 hc10 (by norm_num)
  have hi10 : (2201826127/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (22845283/100000000) := imul_nn (2201826127/10000000000) (22845283/100000000) hp10 hs10 (by norm_num)
  have hS10 : (9998380143/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10661074021/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33640676101/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8569646841/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-524724737/1000000000) (-4842965381/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (8456162137/2500000000) (34760629999/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-3358989/1562500) (-103339063/50000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (3539935789/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4624926009/5000000000) := iadd (3539935789/5000000000) (4624926009/5000000000) (iadd (14288700589/5000000000) (14958832309/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (314158087/312500000) (86487963/80000000) hT hS10 (by norm_num)
  have f2 := imul_py (-16871492219/10000000000) (-8147351243/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (2201826127/1000000000) (22845283/10000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (350247827/1000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (1416056581/2500000000) := isub (350247827/1000000000) (1416056581/2500000000) (isub (2634776127/1000000000) (13841243797/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3539935789/5000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (350247827/1000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (65/128) (33/64) (649/640) (2605419/8388608) (3539935789/5000000000) (350247827/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (319/320) ≤ t) (h4 : t ≤ (1287/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (1287/1280) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2 : (724311/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (730793/1048576) := imul_nn (724311/1048576) (730793/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1421/2048) (3241/1048576) (by norm_num) hx2
  have hc2 : (1917027149/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3853838699/5000000000) := cos_encl2 _ (1421/2048) (isub (1917027149/2500000000) (3853838699/5000000000) (imul_nn (1537574927/2000000000) (7687911359/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19766039/10000000000) (19766039/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1592801683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6418761773/10000000000) := sin_encl2 _ (1421/2048) (iadd (1592801683/2500000000) (6418761773/10000000000) (imul_nn (3197484489/5000000000) (6394999527/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881123/5000000000) (11881123/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5334795397/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2695721673/5000000000) := imul_nn (5334795397/10000000000) (2695721673/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (277032823/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2244929871/5000000000) := imul_nn (277032823/625000000) (2244929871/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15334795397/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7695721673/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (277032823/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2244929871/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3 : (574189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (579347/524288) := imul_nn (574189/524288) (579347/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2253/2048) (2579/524288) (by norm_num) hx3
  have hc3 : (449119487/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4578932007/10000000000) := cos_encl2 _ (2253/2048) (isub (449119487/1000000000) (4578932007/10000000000) (imul_nn (1133759001/2500000000) (4535090873/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-21920567/5000000000) (21920567/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1778020069/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8934824873/10000000000) := sin_encl2 _ (2253/2048) (iadd (1778020069/2000000000) (8934824873/10000000000) (imul_nn (4456204347/5000000000) (2228129131/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22308349/10000000000) (22308349/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2527077983/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1299327623/5000000000) := imul_nn (2527077983/10000000000) (1299327623/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (78159799/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5070730357/10000000000) := imul_nn (78159799/156250000) (5070730357/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (893093669/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (562190581/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (589672019/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9560590099/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp93 rp94 h1 h2
  have hx4 : (1448623/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1461585/1048576) := imul_nn (1448623/1048576) (1461585/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1421/1024) (6481/1048576) (by norm_num) hx4
  have hc4 : (1759986987/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376314131/2000000000) := cos_encl2 _ (1421/1024) (isub (1759986987/10000000000) (376314131/2000000000) (imul_nn (1820761431/10000000000) (1820796211/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-15193611/2500000000) (15193611/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9821396171/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9844091811/10000000000) := sin_encl2 _ (1421/1024) (iadd (9821396171/10000000000) (9844091811/10000000000) (imul_nn (4916325041/5000000000) (98328379/100000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11253911/10000000000) (11253911/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (212965151/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (920626527/10000000000) := imul_nn (212965151/2500000000) (920626527/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1188426469/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4816578121/10000000000) := imul_nn (1188426469/2500000000) (4816578121/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (584804187/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18910725119/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (709422909/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (718858411/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5 : (210293/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (212107/131072) := imul_nn (210293/131072) (212107/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (825/512) (907/131072) (by norm_num) hx5
  have hc5 : (-47434879/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-67211107/2000000000) := cos_encl2 _ (825/512) (isub (-47434879/1000000000) (-67211107/2000000000) (imul_py (-202603507/5000000000) (-405197311/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4321361/625000000) (4321361/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2497185947/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9994590969/10000000000) := sin_encl2 _ (825/512) (iadd (2497185947/2500000000) (9994590969/10000000000) (imul_nn (1998309553/2000000000) (624486687/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2803977/10000000000) (2803977/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-103433579/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-72362539/5000000000) := imul_px (-103433579/5000000000) (-72362539/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (537716829/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4358718031/10000000000) := imul_nn (537716829/1250000000) (4358718031/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9253433413/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18766000041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4622548203/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18735886251/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp97 rp98 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (472313/262144) := imul_nn (468231/262144) (472313/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1837/1024) (2041/262144) (by norm_num) hx6
  have hc6 : (-2288943747/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-53425541/250000000) := cos_encl2 _ (1837/1024) (isub (-2288943747/10000000000) (-53425541/250000000) (imul_py (-276627029/1250000000) (-442589831/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15185503/2000000000) (15185503/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1216816053/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2442321049/2500000000) := sin_encl2 _ (1837/1024) (iadd (1216816053/1250000000) (2442321049/2500000000) (imul_nn (243793963/250000000) (97520541/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1076881/625000000) (1076881/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-908659267/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-104569541/1250000000) := imul_px (-908659267/10000000000) (-104569541/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3810668647/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1939093223/5000000000) := imul_nn (3810668647/10000000000) (1939093223/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (17598207559/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17929443713/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22300861459/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22614072697/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp99 rp100 h1 h2
  have hx7 : (1017029/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1025851/524288) := imul_nn (1017029/524288) (1025851/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1995/1024) (4411/524288) (by norm_num) hx7
  have hc7 : (-940921041/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-450891483/1250000000) := cos_encl2 _ (1995/1024) (isub (-940921041/2500000000) (-450891483/1250000000) (imul_py (-3685473233/10000000000) (-737068559/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-78210931/10000000000) (78210931/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (370590153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9327096927/10000000000) := sin_encl2 _ (1995/1024) (iadd (370590153/400000000) (9327096927/10000000000) (imul_nn (1161970109/1250000000) (232402247/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-31007047/10000000000) (31007047/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-21561537/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-651292093/5000000000) := imul_px (-21561537/156250000) (-651292093/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3345628127/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (427467421/1250000000) := imul_nn (3345628127/10000000000) (427467421/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (16218269191/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16626859527/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12823244793/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5206762413/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2013408771/2500000000) (-7729018911/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12783172153/5000000000) (1047047379/400000000) hT hI7 (by norm_num)
  have e3 := icmul (-150930759/156250000) (-4559044651/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3926570323/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4664538131/5000000000) := iadd (3926570323/5000000000) (4664538131/5000000000) (iadd (8756354611/5000000000) (4611791391/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16167587099/10000000000) (8358893833/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12610127719/10000000000) (-12222155193/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (23419396889/10000000000) (2992271947/1250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1112891679/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (184641203/312500000) := isub (1112891679/2500000000) (184641203/312500000) (isub (7097435573/2500000000) (5865583077/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3926570323/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1112891679/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (67/128) (1287/1280) (6151293/16777216) (3926570323/5000000000) (1112891679/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (319/320) ≤ t) (h4 : t ≤ (1287/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (1287/1280) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2 : (724311/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (730793/1048576) := imul_nn (724311/1048576) (730793/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1421/2048) (3241/1048576) (by norm_num) hx2
  have hc2 : (1917027149/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3853838699/5000000000) := cos_encl2 _ (1421/2048) (isub (1917027149/2500000000) (3853838699/5000000000) (imul_nn (1537574927/2000000000) (7687911359/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19766039/10000000000) (19766039/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1592801683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6418761773/10000000000) := sin_encl2 _ (1421/2048) (iadd (1592801683/2500000000) (6418761773/10000000000) (imul_nn (3197484489/5000000000) (6394999527/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881123/5000000000) (11881123/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1061196897/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2681163093/5000000000) := imul_nn (1061196897/2000000000) (2681163093/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2204293513/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (279100731/625000000) := imul_nn (2204293513/5000000000) (279100731/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3061196897/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7681163093/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2204293513/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (279100731/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3 : (574189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (579347/524288) := imul_nn (574189/524288) (579347/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2253/2048) (2579/524288) (by norm_num) hx3
  have hc3 : (449119487/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4578932007/10000000000) := cos_encl2 _ (2253/2048) (isub (449119487/1000000000) (4578932007/10000000000) (imul_nn (1133759001/2500000000) (4535090873/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-21920567/5000000000) (21920567/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1778020069/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8934824873/10000000000) := sin_encl2 _ (2253/2048) (iadd (1778020069/2000000000) (8934824873/10000000000) (imul_nn (4456204347/5000000000) (2228129131/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22308349/10000000000) (22308349/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2505481067/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2576446743/10000000000) := imul_nn (2505481067/10000000000) (2576446743/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2479738549/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5027395123/10000000000) := imul_nn (2479738549/5000000000) (5027395123/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1113216597/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17938772929/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2342016031/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9493006819/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4 : (1448623/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1461585/1048576) := imul_nn (1448623/1048576) (1461585/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1421/1024) (6481/1048576) (by norm_num) hx4
  have hc4 : (1759986987/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376314131/2000000000) := cos_encl2 _ (1421/1024) (isub (1759986987/10000000000) (376314131/2000000000) (imul_nn (1820761431/10000000000) (1820796211/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-15193611/2500000000) (15193611/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9821396171/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9844091811/10000000000) := sin_encl2 _ (1421/1024) (iadd (9821396171/10000000000) (9844091811/10000000000) (imul_nn (4916325041/5000000000) (98328379/100000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11253911/10000000000) (11253911/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (842684389/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11383869/125000000) := imul_nn (842684389/10000000000) (11383869/125000000) hp4 hc4 (by norm_num)
  have hi4 : (4702499109/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4764693847/10000000000) := imul_nn (4702499109/10000000000) (4764693847/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18654149941/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18849482449/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14070563233/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7128850333/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (210293/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (212107/131072) := imul_nn (210293/131072) (212107/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (825/512) (907/131072) (by norm_num) hx5
  have hc5 : (-47434879/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-67211107/2000000000) := cos_encl2 _ (825/512) (isub (-47434879/1000000000) (-67211107/2000000000) (imul_py (-202603507/5000000000) (-405197311/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4321361/625000000) (4321361/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2497185947/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9994590969/10000000000) := sin_encl2 _ (825/512) (iadd (2497185947/2500000000) (9994590969/10000000000) (imul_nn (1998309553/2000000000) (624486687/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2803977/10000000000) (2803977/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-51070587/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-17864591/1250000000) := imul_px (-51070587/2500000000) (-17864591/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4247984129/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1076063937/2500000000) := imul_nn (4247984129/10000000000) (1076063937/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (18449867593/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18706565721/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9159273681/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9280978207/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (472313/262144) := imul_nn (468231/262144) (472313/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1837/1024) (2041/262144) (by norm_num) hx6
  have hc6 : (-2288943747/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-53425541/250000000) := cos_encl2 _ (1837/1024) (isub (-2288943747/10000000000) (-53425541/250000000) (imul_py (-276627029/1250000000) (-442589831/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15185503/2000000000) (15185503/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1216816053/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2442321049/2500000000) := sin_encl2 _ (1837/1024) (iadd (1216816053/1250000000) (2442321049/2500000000) (imul_nn (243793963/250000000) (97520541/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1076881/625000000) (1076881/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-448014143/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-824927753/10000000000) := imul_px (-448014143/5000000000) (-824927753/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3757698339/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3824277019/10000000000) := imul_nn (3757698339/10000000000) (3824277019/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17553839307/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1117602373/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22076245701/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22386233433/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1704343619/2000000000) (-329134487/400000000) hM hS6 (by norm_num)
  have e2 := imul_nn (22007257433/10000000000) (5627164537/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-1344042429/2500000000) (-2474783259/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (4054684811/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1866145891/2000000000) := iadd (4054684811/5000000000) (1866145891/2000000000) (iadd (6742769669/5000000000) (14280295973/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17498983559/10000000000) (1123714261/625000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10668439371/10000000000) (-2587060043/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (11273095017/5000000000) (11472831057/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4901561617/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6101677513/10000000000) := isub (4901561617/10000000000) (6101677513/10000000000) (isub (27847223731/10000000000) (28647867547/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4054684811/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4901561617/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (67/128) (17/32) (1287/1280) (6567597/16777216) (4054684811/5000000000) (4901561617/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (1287/1280) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/1280) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp89 rp90 h1 h2
  have hx2 : (730353/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (730353/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1433/2048) (3343/1048576) (by norm_num) hx2
  have hc2 : (7629738647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1917710069/2500000000) := cos_encl2 _ (1433/2048) (isub (7629738647/10000000000) (1917710069/2500000000) (imul_nn (7650270021/10000000000) (3825154451/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-10265687/5000000000) (10265687/5000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6415512913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464326053/10000000000) := sin_encl2 _ (1433/2048) (iadd (6415512913/10000000000) (6464326053/10000000000) (imul_nn (3219951559/5000000000) (804991981/1250000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-4878041/2000000000) (4878041/2000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5308100961/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1341419037/2500000000) := imul_nn (5308100961/10000000000) (1341419037/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4463349511/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4521731501/10000000000) := imul_nn (4463349511/10000000000) (4521731501/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15308100961/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3841419037/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4463349511/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4521731501/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3 : (579139/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (584125/524288) := imul_nn (579139/524288) (584125/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (71/64) (2493/524288) (by norm_num) hx3
  have hc3 : (1102396163/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2247394923/5000000000) := cos_encl2 _ (71/64) (isub (1102396163/2500000000) (2247394923/5000000000) (imul_nn (2226081041/5000000000) (69565819/156250000) pt50.1 hd3.1 (by norm_num)) (imul_px (-4257743/1000000000) (4257743/1000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (558308399/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4487688167/5000000000) := sin_encl2 _ (71/64) (iadd (558308399/625000000) (4487688167/5000000000) (imul_nn (1119263093/1250000000) (4477102987/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-529259/250000000) (529259/250000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1240579023/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (637725631/2500000000) := imul_nn (1240579023/5000000000) (637725631/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5026328731/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5093744297/10000000000) := imul_nn (5026328731/10000000000) (5093744297/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17789259007/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1119786167/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4744839121/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4807737899/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp93 rp94 h1 h2
  have hx4 : (91349/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92139/65536) := imul_nn (91349/65536) (92139/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2867/2048) (395/65536) (by norm_num) hx4
  have hc4 : (410302161/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (352005603/2000000000) := cos_encl2 _ (2867/2048) (isub (410302161/2500000000) (352005603/2000000000) (imul_nn (425150721/2500000000) (68025351/400000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-185607/31250000) (185607/31250000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (492195109/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9864581367/10000000000) := sin_encl2 _ (2867/2048) (iadd (492195109/500000000) (9864581367/10000000000) (imul_nn (9854152277/10000000000) (985433127/1000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-10250097/10000000000) (10250097/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (794370071/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (53822337/625000000) := imul_nn (794370071/10000000000) (53822337/625000000) hp4 hc4 (by norm_num)
  have hi4 : (595574891/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4826603377/10000000000) := imul_nn (595574891/1250000000) (4826603377/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9291814539/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (146701063/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1425427737/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (577683167/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp95 rp96 h1 h2
  have hx5 : (1696521/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1696521/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13/8) (7415/1048576) (by norm_num) hx5
  have hc5 : (-306191223/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-471146709/10000000000) := cos_encl2 _ (13/8) (isub (-306191223/5000000000) (-471146709/10000000000) (imul_py (-541771351/10000000000) (-135439451/2500000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-14122219/2000000000) (14122219/2000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499457227/500000000) := sin_encl2 _ (13/8) (iadd (9981232607/10000000000) (499457227/500000000) (imul_nn (9985063741/10000000000) (4992656703/5000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1915567/5000000000) (1915567/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-133532349/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-202903203/10000000000) := imul_px (-133532349/5000000000) (-202903203/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (107462497/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2178171401/5000000000) := imul_nn (107462497/250000000) (2178171401/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (915828219/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18574832861/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (74211109/40000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18798421977/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp97 rp98 h1 h2
  have hx6 : (1888703/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1905217/1048576) := imul_nn (1888703/1048576) (1905217/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3705/2048) (8257/1048576) (by norm_num) hx6
  have hc6 : (-609222763/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1141889059/5000000000) := cos_encl2 _ (3705/2048) (isub (-609222763/2500000000) (-1141889059/5000000000) (imul_py (-295046397/1250000000) (-1180148997/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-19129969/2500000000) (19129969/2500000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2424638101/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9736027117/10000000000) := sin_encl2 _ (3705/2048) (iadd (2424638101/2500000000) (9736027117/10000000000) (imul_nn (9717139121/10000000000) (24293601/25000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-18586717/10000000000) (18586717/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-38695641/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-894005471/10000000000) := imul_px (-38695641/400000000) (-894005471/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (379658551/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (966246033/2500000000) := imul_nn (379658551/1000000000) (966246033/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3469834671/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1768082739/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (558734069/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22663406109/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp99 rp100 h1 h2
  have hx7 : (2051447/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2051447/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (503/256) (8841/1048576) (by norm_num) hx7
  have hc7 : (-489642577/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3761298703/10000000000) := cos_encl2 _ (503/256) (isub (-489642577/1250000000) (-3761298703/10000000000) (imul_py (-3839287893/10000000000) (-1919575713/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-77852723/10000000000) (77852723/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9200928137/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4632998877/5000000000) := sin_encl2 _ (503/256) (iadd (9200928137/10000000000) (4632998877/5000000000) (imul_nn (4616649421/5000000000) (9233627049/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-6474141/2000000000) (6474141/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-718101253/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-16978199/125000000) := imul_px (-718101253/5000000000) (-16978199/125000000) hp7 hc7 (by norm_num)
  have hi7 : (3322579807/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3397337623/10000000000) := imul_nn (3322579807/10000000000) (3397337623/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15912970849/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1632257147/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25671942567/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6515185933/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8 : (548021/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (552779/262144) := imul_nn (548021/262144) (552779/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1075/512) (2379/262144) (by norm_num) hx8
  have hc8 : (-2561722157/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4966525431/10000000000) := cos_encl2 _ (1075/512) (isub (-2561722157/5000000000) (-4966525431/10000000000) (imul_py (-4036071/8000000) (-1008976199/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-19588891/2500000000) (19588891/2500000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1717584901/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (347194003/400000000) := sin_encl2 _ (1075/512) (iadd (1717584901/2000000000) (347194003/400000000) (imul_nn (8633709517/10000000000) (8634065063/10000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-11446253/2500000000) (11446253/2500000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1753502733/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1672404471/10000000000) := imul_px (-1753502733/10000000000) (-1672404471/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (722964351/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2970685323/10000000000) := imul_nn (722964351/2500000000) (2970685323/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3539867029/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14650166999/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28563799971/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5806285811/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-7096174641/10000000000) (-1686967881/2500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (7180002063/2500000000) (29439683527/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1753502733/1250000000) (-1672404471/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7595811747/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1862515247/2000000000) := iadd (7595811747/10000000000) (1862515247/2000000000) (iadd (21623833611/10000000000) (22691812003/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14236902707/10000000000) (14856184973/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14062098449/10000000000) (-13612435923/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (722964351/312500000) (2970685323/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2041928023/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (578342419/1000000000) := isub (2041928023/5000000000) (578342419/1000000000) (isub (2784933863/1000000000) (14459141711/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7595811747/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2041928023/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (33/64) (67/128) (649/640) (5742015/16777216) (7595811747/10000000000) (2041928023/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1287/1280) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/1280) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2 : (730353/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (730353/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1433/2048) (3343/1048576) (by norm_num) hx2
  have hc2 : (7629738647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1917710069/2500000000) := cos_encl2 _ (1433/2048) (isub (7629738647/10000000000) (1917710069/2500000000) (imul_nn (7650270021/10000000000) (3825154451/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-10265687/5000000000) (10265687/5000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6415512913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464326053/10000000000) := sin_encl2 _ (1433/2048) (iadd (6415512913/10000000000) (6464326053/10000000000) (imul_nn (3219951559/5000000000) (804991981/1250000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-4878041/2000000000) (4878041/2000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1055886843/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2668349073/5000000000) := imul_nn (1055886843/2000000000) (2668349073/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (44392449/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (140540979/312500000) := imul_nn (44392449/100000000) (140540979/312500000) hp2 hs2 (by norm_num)
  have hS2 : (3055886843/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7668349073/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (44392449/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (140540979/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3 : (579139/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (584125/524288) := imul_nn (579139/524288) (584125/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (71/64) (2493/524288) (by norm_num) hx3
  have hc3 : (1102396163/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2247394923/5000000000) := cos_encl2 _ (71/64) (isub (1102396163/2500000000) (2247394923/5000000000) (imul_nn (2226081041/5000000000) (69565819/156250000) pt50.1 hd3.1 (by norm_num)) (imul_px (-4257743/1000000000) (4257743/1000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (558308399/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4487688167/5000000000) := sin_encl2 _ (71/64) (iadd (558308399/625000000) (4487688167/5000000000) (imul_nn (1119263093/1250000000) (4477102987/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-529259/250000000) (529259/250000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2459953571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2529102123/10000000000) := imul_nn (2459953571/10000000000) (2529102123/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (996674543/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5050212383/10000000000) := imul_nn (996674543/2000000000) (5050212383/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8869693893/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17865800269/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1884523523/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9547523711/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4 : (91349/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92139/65536) := imul_nn (91349/65536) (92139/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2867/2048) (395/65536) (by norm_num) hx4
  have hc4 : (410302161/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (352005603/2000000000) := cos_encl2 _ (2867/2048) (isub (410302161/2500000000) (352005603/2000000000) (imul_nn (425150721/2500000000) (68025351/400000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-185607/31250000) (185607/31250000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (492195109/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9864581367/10000000000) := sin_encl2 _ (2867/2048) (iadd (492195109/500000000) (9864581367/10000000000) (imul_nn (9854152277/10000000000) (985433127/1000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-10250097/10000000000) (10250097/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (392906571/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (212970247/2500000000) := imul_nn (392906571/5000000000) (212970247/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (235663751/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (596826389/1250000000) := imul_nn (235663751/500000000) (596826389/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (578912529/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18717681257/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2827178527/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14322134823/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (1696521/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1696521/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13/8) (7415/1048576) (by norm_num) hx5
  have hc5 : (-306191223/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-471146709/10000000000) := cos_encl2 _ (13/8) (isub (-306191223/5000000000) (-471146709/10000000000) (imul_py (-541771351/10000000000) (-135439451/2500000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-14122219/2000000000) (14122219/2000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499457227/500000000) := sin_encl2 _ (13/8) (iadd (9981232607/10000000000) (499457227/500000000) (imul_nn (9985063741/10000000000) (4992656703/5000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1915567/5000000000) (1915567/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-131863859/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-25045989/1250000000) := imul_px (-131863859/5000000000) (-25045989/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1061197449/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4301910197/10000000000) := imul_nn (1061197449/2500000000) (4301910197/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1826147321/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3703462669/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18380682431/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (931202251/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6 : (1888703/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1905217/1048576) := imul_nn (1888703/1048576) (1905217/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3705/2048) (8257/1048576) (by norm_num) hx6
  have hc6 : (-609222763/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1141889059/5000000000) := cos_encl2 _ (3705/2048) (isub (-609222763/2500000000) (-1141889059/5000000000) (imul_py (-295046397/1250000000) (-1180148997/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-19129969/2500000000) (19129969/2500000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2424638101/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9736027117/10000000000) := sin_encl2 _ (3705/2048) (iadd (2424638101/2500000000) (9736027117/10000000000) (imul_nn (9717139121/10000000000) (24293601/25000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-18586717/10000000000) (18586717/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-59621477/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-440789161/5000000000) := imul_px (-59621477/625000000) (-440789161/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (748762193/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1905629113/5000000000) := imul_nn (748762193/2000000000) (1905629113/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (8653764789/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17635735023/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5531123349/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11217651623/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp113 rp114 h1 h2
  have hx7 : (2051447/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2051447/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (503/256) (8841/1048576) (by norm_num) hx7
  have hc7 : (-489642577/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3761298703/10000000000) := cos_encl2 _ (503/256) (isub (-489642577/1250000000) (-3761298703/10000000000) (imul_py (-3839287893/10000000000) (-1919575713/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-77852723/10000000000) (77852723/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9200928137/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4632998877/5000000000) := sin_encl2 _ (503/256) (iadd (9200928137/10000000000) (4632998877/5000000000) (imul_nn (4616649421/5000000000) (9233627049/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-6474141/2000000000) (6474141/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-282906743/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-267552661/2000000000) := imul_px (-282906743/2000000000) (-267552661/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1636225279/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3346080089/10000000000) := imul_nn (1636225279/5000000000) (3346080089/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15892995863/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8148985859/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12698471977/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5156276667/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-7767002147/10000000000) (-744984181/1000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25535833491/10000000000) (26143934039/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1980347201/2000000000) (-1872868627/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7867095339/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4664874547/5000000000) := iadd (7867095339/10000000000) (4664874547/5000000000) (iadd (1110551959/625000000) (18694092229/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3994977671/2500000000) (8263580973/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-767902531/625000000) (-5952408739/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (11453576953/5000000000) (23422560623/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4462167539/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (738306067/1250000000) := isub (4462167539/10000000000) (738306067/1250000000) (isub (13942364081/5000000000) (14406801221/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7867095339/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4462167539/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (67/128) (17/32) (649/640) (6058485/16777216) (7867095339/10000000000) (4462167539/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (319/320) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (1287/1280) with g2 | g2
    · 
      rcases le_total σ (65/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (65/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (1287/1280) with g5 | g5
    · 
      rcases le_total σ (67/128) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (67/128) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (319/320) ≤ |s.im| → |s.im| ≤ (649/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c25
end EM

#print axioms EM.RB_T110_c25.zeta_ne_zero_rect
