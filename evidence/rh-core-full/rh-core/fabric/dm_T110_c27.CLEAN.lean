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

namespace RB_T110_c27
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

theorem pt0 : ((3843955679/5000000000) ≤ Real.cos (1421/2048) ∧ Real.cos (1421/2048) ≤ (7687911359/10000000000)) ∧ ((3197499763/5000000000) ≤ Real.sin (1421/2048) ∧ Real.sin (1421/2048) ≤ (6394999527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((566886359/1250000000) ≤ Real.cos (2253/2048) ∧ Real.cos (2253/2048) ≤ (4535090873/10000000000)) ∧ ((8912516523/10000000000) ≤ Real.sin (2253/2048) ∧ Real.sin (2253/2048) ≤ (2228129131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((182079621/1000000000) ≤ Real.cos (1421/1024) ∧ Real.cos (1421/1024) ≤ (1820796211/10000000000)) ∧ ((9832837899/10000000000) ≤ Real.sin (1421/1024) ∧ Real.sin (1421/1024) ≤ (98328379/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-202603507/5000000000) ≤ Real.cos (825/512) ∧ Real.cos (825/512) ≤ (-405207013/10000000000)) ∧ ((9991786991/10000000000) ≤ Real.sin (825/512) ∧ Real.sin (825/512) ≤ (624486687/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-276627029/1250000000) ≤ Real.cos (1837/1024) ∧ Real.cos (1837/1024) ≤ (-2213016231/10000000000)) ∧ ((9752054099/10000000000) ≤ Real.sin (1837/1024) ∧ Real.sin (1837/1024) ≤ (97520541/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3685473233/10000000000) ≤ Real.cos (1995/1024) ∧ Real.cos (1995/1024) ≤ (-230342077/625000000)) ∧ ((9296089879/10000000000) ≤ Real.sin (1995/1024) ∧ Real.sin (1995/1024) ≤ (232402247/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((7650308901/10000000000) ≤ Real.cos (1433/2048) ∧ Real.cos (1433/2048) ≤ (3825154451/5000000000)) ∧ ((6439935847/10000000000) ≤ Real.sin (1433/2048) ∧ Real.sin (1433/2048) ≤ (804991981/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((890442483/2000000000) ≤ Real.cos (71/64) ∧ Real.cos (71/64) ≤ (69565819/156250000)) ∧ ((8954205973/10000000000) ≤ Real.sin (71/64) ∧ Real.sin (71/64) ≤ (4477102987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((850316887/5000000000) ≤ Real.cos (2867/2048) ∧ Real.cos (2867/2048) ≤ (68025351/400000000)) ∧ ((9854331269/10000000000) ≤ Real.sin (2867/2048) ∧ Real.sin (2867/2048) ≤ (985433127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((-541771351/10000000000) ≤ Real.cos (13/8) ∧ Real.cos (13/8) ≤ (-10835427/200000000)) ∧ ((1997062681/2000000000) ≤ Real.sin (13/8) ∧ Real.sin (13/8) ≤ (4992656703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((-295046397/1250000000) ≤ Real.cos (3705/2048) ∧ Real.cos (3705/2048) ≤ (-94414847/400000000)) ∧ ((9717440399/10000000000) ≤ Real.sin (3705/2048) ∧ Real.sin (3705/2048) ≤ (24293601/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((-3839287893/10000000000) ≤ Real.cos (503/256) ∧ Real.cos (503/256) ≤ (-959821973/2500000000)) ∧ ((1154203381/1250000000) ≤ Real.sin (503/256) ∧ Real.sin (503/256) ≤ (9233627049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((1123970219/2500000000) ≤ Real.cos (1131/1024) ∧ Real.cos (1131/1024) ≤ (4495880877/10000000000)) ∧ ((4466179999/5000000000) ≤ Real.sin (1131/1024) ∧ Real.sin (1131/1024) ≤ (8932359999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((219793059/1250000000) ≤ Real.cos (2855/2048) ∧ Real.cos (2855/2048) ≤ (1758344473/10000000000)) ∧ ((1968839503/2000000000) ≤ Real.sin (2855/2048) ∧ Real.sin (2855/2048) ≤ (2461049379/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-572283961/2500000000) ≤ Real.cos (1845/1024) ∧ Real.cos (1845/1024) ≤ (-2289135843/10000000000)) ∧ ((4867233739/5000000000) ≤ Real.sin (1845/1024) ∧ Real.sin (1845/1024) ≤ (9734467479/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7609276551/10000000000) ≤ Real.cos (723/1024) ∧ Real.cos (723/1024) ≤ (951159569/1250000000)) ∧ ((6488367311/10000000000) ≤ Real.sin (723/1024) ∧ Real.sin (723/1024) ≤ (405522957/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((2184475381/5000000000) ≤ Real.cos (2291/2048) ∧ Real.cos (2291/2048) ≤ (4368950763/10000000000)) ∧ ((2248781187/2500000000) ≤ Real.sin (2291/2048) ∧ Real.sin (2291/2048) ≤ (8995124749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((1981299/12500000) ≤ Real.cos (2891/2048) ∧ Real.cos (2891/2048) ≤ (1585039201/10000000000)) ∧ ((9873583479/10000000000) ≤ Real.sin (2891/2048) ∧ Real.sin (2891/2048) ≤ (246839587/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-2511911879/10000000000) ≤ Real.cos (3737/2048) ∧ Real.cos (3737/2048) ≤ (-1255955939/5000000000)) ∧ ((9679374913/10000000000) ≤ Real.sin (3737/2048) ∧ Real.sin (3737/2048) ≤ (4839687457/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-499005553/1250000000) ≤ Real.cos (2029/1024) ∧ Real.cos (2029/1024) ≤ (-3992044423/10000000000)) ∧ ((9168619379/10000000000) ≤ Real.sin (2029/1024) ∧ Real.sin (2029/1024) ≤ (458430969/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-1300060867/2500000000) ≤ Real.cos (4337/2048) ∧ Real.cos (4337/2048) ≤ (-5200243467/10000000000)) ∧ ((4270757189/5000000000) ≤ Real.sin (4337/2048) ∧ Real.sin (4337/2048) ≤ (8541514379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((7571128369/10000000000) ≤ Real.cos (729/1024) ∧ Real.cos (729/1024) ≤ (757112837/1000000000)) ∧ ((6532841281/10000000000) ≤ Real.sin (729/1024) ∧ Real.sin (729/1024) ≤ (3266420641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((4280900817/10000000000) ≤ Real.cos (2311/2048) ∧ Real.cos (2311/2048) ≤ (2140450409/5000000000)) ∧ ((9037360687/10000000000) ≤ Real.sin (2311/2048) ∧ Real.sin (2311/2048) ≤ (564835043/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((732198479/5000000000) ≤ Real.cos (729/512) ∧ Real.cos (729/512) ≤ (1464396959/10000000000)) ∧ ((1236524499/1250000000) ≤ Real.sin (729/512) ∧ Real.sin (729/512) ≤ (9892195993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-819437207/10000000000) ≤ Real.cos (3385/2048) ∧ Real.cos (3385/2048) ≤ (-409718603/5000000000)) ∧ ((4983184791/5000000000) ≤ Real.sin (3385/2048) ∧ Real.sin (3385/2048) ≤ (9966369583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-2658132501/10000000000) ≤ Real.cos (471/256) ∧ Real.cos (471/256) ≤ (-1063253/4000000)) ∧ ((2410061353/2500000000) ≤ Real.sin (471/256) ∧ Real.sin (471/256) ≤ (9640245413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-4148144119/10000000000) ≤ Real.cos (4093/2048) ∧ Real.cos (4093/2048) ≤ (-2074072059/5000000000)) ∧ ((9099060411/10000000000) ≤ Real.sin (4093/2048) ∧ Real.sin (4093/2048) ≤ (2274765103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-5349576151/10000000000) ≤ Real.cos (4373/2048) ∧ Real.cos (4373/2048) ≤ (-106991523/200000000)) ∧ ((8448788967/10000000000) ≤ Real.sin (4373/2048) ∧ Real.sin (4373/2048) ≤ (1056098621/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-1782819373/2500000000) ≤ Real.cos (4843/2048) ∧ Real.cos (4843/2048) ≤ (-7131277491/10000000000)) ∧ ((1752585257/2500000000) ≤ Real.sin (4843/2048) ∧ Real.sin (4843/2048) ≤ (7010341029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (319/320) ≤ t) (h4 : t ≤ (1287/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (1287/1280) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (724311/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (730793/1048576) := imul_nn (724311/1048576) (730793/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1421/2048) (3241/1048576) (by norm_num) hx2
  have hc2 : (1917027149/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3853838699/5000000000) := cos_encl2 _ (1421/2048) (isub (1917027149/2500000000) (3853838699/5000000000) (imul_nn (1537574927/2000000000) (7687911359/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19766039/10000000000) (19766039/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1592801683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6418761773/10000000000) := sin_encl2 _ (1421/2048) (iadd (1592801683/2500000000) (6418761773/10000000000) (imul_nn (3197484489/5000000000) (6394999527/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881123/5000000000) (11881123/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (13122071/25000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1066673321/2000000000) := imul_nn (13122071/25000000) (1066673321/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4361097709/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2220747439/5000000000) := imul_nn (4361097709/10000000000) (2220747439/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (38122071/25000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3066673321/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4361097709/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2220747439/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (574189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (579347/524288) := imul_nn (574189/524288) (579347/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2253/2048) (2579/524288) (by norm_num) hx3
  have hc3 : (449119487/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4578932007/10000000000) := cos_encl2 _ (2253/2048) (isub (449119487/1000000000) (4578932007/10000000000) (imul_nn (1133759001/2500000000) (4535090873/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-21920567/5000000000) (21920567/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1778020069/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8934824873/10000000000) := sin_encl2 _ (2253/2048) (iadd (1778020069/2000000000) (8934824873/10000000000) (imul_nn (4456204347/5000000000) (2228129131/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22308349/10000000000) (22308349/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (615709873/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2554427923/10000000000) := imul_nn (615709873/2500000000) (2554427923/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4875070187/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4984430017/10000000000) := imul_nn (4875070187/10000000000) (4984430017/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4427916973/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (558993579/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1154520987/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1885184979/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1448623/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1461585/1048576) := imul_nn (1448623/1048576) (1461585/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1421/1024) (6481/1048576) (by norm_num) hx4
  have hc4 : (1759986987/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376314131/2000000000) := cos_encl2 _ (1421/1024) (isub (1759986987/10000000000) (376314131/2000000000) (imul_nn (1820761431/10000000000) (1820796211/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-15193611/2500000000) (15193611/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9821396171/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9844091811/10000000000) := sin_encl2 _ (1421/1024) (iadd (9821396171/10000000000) (9844091811/10000000000) (imul_nn (4916325041/5000000000) (98328379/100000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11253911/10000000000) (11253911/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (824627367/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (14076553/156250000) := imul_nn (824627367/10000000000) (14076553/156250000) hp4 hc4 (by norm_num)
  have hi4 : (287608379/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (754139/1600000) := imul_nn (287608379/625000000) (754139/1600000) hp4 hs4 (by norm_num)
  have hS4 : (18536295259/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (117429337/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (345947549/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2827858729/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (210293/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (212107/131072) := imul_nn (210293/131072) (212107/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (825/512) (907/131072) (by norm_num) hx5
  have hc5 : (-47434879/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-67211107/2000000000) := cos_encl2 _ (825/512) (isub (-47434879/1000000000) (-67211107/2000000000) (imul_py (-202603507/5000000000) (-405197311/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4321361/625000000) (4321361/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2497185947/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9994590969/10000000000) := sin_encl2 _ (825/512) (iadd (2497185947/2500000000) (9994590969/10000000000) (imul_nn (1998309553/2000000000) (624486687/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2803977/10000000000) (2803977/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-100864913/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-34841887/2500000000) := imul_px (-100864913/5000000000) (-34841887/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (828498027/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4250473781/10000000000) := imul_nn (828498027/2000000000) (4250473781/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18334565433/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4662331593/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3596078419/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9194883713/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (472313/262144) := imul_nn (468231/262144) (472313/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1837/1024) (2041/262144) (by norm_num) hx6
  have hc6 : (-2288943747/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-53425541/250000000) := cos_encl2 _ (1837/1024) (isub (-2288943747/10000000000) (-53425541/250000000) (imul_py (-276627029/1250000000) (-442589831/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-15185503/2000000000) (15185503/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1216816053/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2442321049/2500000000) := sin_encl2 _ (1837/1024) (iadd (1216816053/1250000000) (2442321049/2500000000) (imul_nn (243793963/250000000) (97520541/100000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1076881/625000000) (1076881/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-883573029/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-160430621/2000000000) := imul_px (-883573029/10000000000) (-160430621/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3653955607/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3771117587/10000000000) := imul_nn (3653955607/10000000000) (3771117587/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4362748101/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17847173267/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10817173851/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22160885013/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1017029/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1025851/524288) := imul_nn (1017029/524288) (1025851/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1995/1024) (4411/524288) (by norm_num) hx7
  have hc7 : (-940921041/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-450891483/1250000000) := cos_encl2 _ (1995/1024) (isub (-940921041/2500000000) (-450891483/1250000000) (imul_py (-3685473233/10000000000) (-737068559/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-78210931/10000000000) (78210931/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (370590153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9327096927/10000000000) := sin_encl2 _ (1995/1024) (iadd (370590153/400000000) (9327096927/10000000000) (imul_nn (1161970109/1250000000) (232402247/250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-31007047/10000000000) (31007047/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1338612853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-155563917/1250000000) := imul_px (-1338612853/10000000000) (-155563917/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3196470659/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (663465439/2000000000) := imul_nn (3196470659/10000000000) (663465439/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (16112379551/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16602661931/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24830818361/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1592388263/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-7782497781/10000000000) (-57038453/78125000) hM hS7 (by norm_num)
  have e2 := imul_nn (24753222053/10000000000) (12808773091/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-9370289971/10000000000) (-1088947419/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7600434301/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4802522423/5000000000) := iadd (7600434301/10000000000) (4802522423/5000000000) (iadd (1060670267/625000000) (9158312099/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4015507091/2500000000) (16693457739/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11942911973/10000000000) (-11251464569/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (22375294613/10000000000) (4644258073/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (511525321/1250000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6261075099/10000000000) := isub (511525321/1250000000) (6261075099/10000000000) (isub (27313492933/10000000000) (1789773107/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7600434301/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (511525321/1250000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (35/64) (1287/1280) (2983539/8388608) (7600434301/10000000000) (511525321/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1287/1280) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/1280) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (730353/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (730353/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1433/2048) (3343/1048576) (by norm_num) hx2
  have hc2 : (7629738647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1917710069/2500000000) := cos_encl2 _ (1433/2048) (isub (7629738647/10000000000) (1917710069/2500000000) (imul_nn (7650270021/10000000000) (3825154451/5000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-10265687/5000000000) (10265687/5000000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6415512913/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464326053/10000000000) := sin_encl2 _ (1433/2048) (iadd (6415512913/10000000000) (6464326053/10000000000) (imul_nn (3219951559/5000000000) (804991981/1250000000) pt18.2 hd2.1 (by norm_num)) (imul_px (-4878041/2000000000) (4878041/2000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5222564129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5307876971/10000000000) := imul_nn (5222564129/10000000000) (5307876971/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4391425337/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2236511657/5000000000) := imul_nn (4391425337/10000000000) (2236511657/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15222564129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15307876971/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4391425337/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2236511657/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (579139/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (584125/524288) := imul_nn (579139/524288) (584125/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (71/64) (2493/524288) (by norm_num) hx3
  have hc3 : (1102396163/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2247394923/5000000000) := cos_encl2 _ (71/64) (isub (1102396163/2500000000) (2247394923/5000000000) (imul_nn (2226081041/5000000000) (69565819/156250000) pt19.1 hd3.1 (by norm_num)) (imul_px (-4257743/1000000000) (4257743/1000000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (558308399/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4487688167/5000000000) := sin_encl2 _ (71/64) (iadd (558308399/625000000) (4487688167/5000000000) (imul_nn (1119263093/1250000000) (4477102987/5000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-529259/250000000) (529259/250000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2418086843/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2507487919/10000000000) := imul_nn (2418086843/10000000000) (2507487919/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2449279559/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1251763069/2500000000) := imul_nn (2449279559/5000000000) (1251763069/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4410162743/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1781536489/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1857996891/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (948007559/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (91349/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (92139/65536) := imul_nn (91349/65536) (92139/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2867/2048) (395/65536) (by norm_num) hx4
  have hc4 : (410302161/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (352005603/2000000000) := cos_encl2 _ (2867/2048) (isub (410302161/2500000000) (352005603/2000000000) (imul_nn (425150721/2500000000) (68025351/400000000) pt20.1 hd4.1 (by norm_num)) (imul_px (-185607/31250000) (185607/31250000) pt20.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (492195109/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9864581367/10000000000) := sin_encl2 _ (2867/2048) (iadd (492195109/500000000) (9864581367/10000000000) (imul_nn (9854152277/10000000000) (985433127/1000000000) pt20.2 hd4.1 (by norm_num)) (imul_px (-10250097/10000000000) (10250097/10000000000) pt20.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (192243689/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (842704559/10000000000) := imul_nn (192243689/2500000000) (842704559/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4612279069/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2361589593/5000000000) := imul_nn (4612279069/10000000000) (2361589593/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (143825201/78125000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18658069449/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3475565881/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1775406847/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1696521/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1696521/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13/8) (7415/1048576) (by norm_num) hx5
  have hc5 : (-306191223/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-471146709/10000000000) := cos_encl2 _ (13/8) (isub (-306191223/5000000000) (-471146709/10000000000) (imul_py (-541771351/10000000000) (-135439451/2500000000) pt21.1 hd5.1 (by norm_num)) (imul_px (-14122219/2000000000) (14122219/2000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499457227/500000000) := sin_encl2 _ (13/8) (iadd (9981232607/10000000000) (499457227/500000000) (imul_nn (9985063741/10000000000) (4992656703/5000000000) pt21.2 hd5.1 (by norm_num)) (imul_nx (-1915567/5000000000) (1915567/5000000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-130216211/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-48847999/2500000000) := imul_px (-130216211/5000000000) (-48847999/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (413937513/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2124078769/5000000000) := imul_nn (413937513/1000000000) (2124078769/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9074596653/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18462677453/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9020819327/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9225706157/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1888703/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1905217/1048576) := imul_nn (1888703/1048576) (1905217/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3705/2048) (8257/1048576) (by norm_num) hx6
  have hc6 : (-609222763/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1141889059/5000000000) := cos_encl2 _ (3705/2048) (isub (-609222763/2500000000) (-1141889059/5000000000) (imul_py (-295046397/1250000000) (-1180148997/5000000000) pt22.1 hd6.1 (by norm_num)) (imul_px (-19129969/2500000000) (19129969/2500000000) pt22.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2424638101/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9736027117/10000000000) := sin_encl2 _ (3705/2048) (iadd (2424638101/2500000000) (9736027117/10000000000) (imul_nn (9717139121/10000000000) (24293601/25000000) pt22.2 hd6.1 (by norm_num)) (imul_nx (-18586717/10000000000) (18586717/10000000000) pt22.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-470341661/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-428619831/5000000000) := imul_px (-470341661/5000000000) (-428619831/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3640451637/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3758279763/10000000000) := imul_nn (3640451637/10000000000) (3758279763/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (537765937/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17605437791/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21682090291/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22209692077/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2051447/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2051447/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (503/256) (8841/1048576) (by norm_num) hx7
  have hc7 : (-489642577/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3761298703/10000000000) := cos_encl2 _ (503/256) (isub (-489642577/1250000000) (-3761298703/10000000000) (imul_py (-3839287893/10000000000) (-1919575713/5000000000) pt23.1 hd7.1 (by norm_num)) (imul_px (-77852723/10000000000) (77852723/10000000000) pt23.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9200928137/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4632998877/5000000000) := sin_encl2 _ (503/256) (iadd (9200928137/10000000000) (4632998877/5000000000) (imul_nn (4616649421/5000000000) (9233627049/10000000000) pt23.2 hd7.1 (by norm_num)) (imul_nx (-6474141/2000000000) (6474141/2000000000) pt23.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1393192029/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1297701069/10000000000) := imul_px (-1393192029/10000000000) (-1297701069/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3174449897/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3295596323/10000000000) := imul_nn (3174449897/10000000000) (3295596323/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3163063591/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8153868361/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6214135047/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (63763221/25000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-7644251589/10000000000) (-1791578987/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (3124059299/1250000000) (25863956519/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-9752344203/10000000000) (-9083907483/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (37979393/50000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (300429159/312500000) := iadd (37979393/50000000) (300429159/312500000) (iadd (17348222803/10000000000) (18697640571/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (636072319/400000000) (1653706427/1000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5977801969/5000000000) (-2815779943/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (22221149279/10000000000) (23069174261/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2047876743/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6271518929/10000000000) := isub (2047876743/5000000000) (6271518929/10000000000) (isub (27164927747/10000000000) (1780791763/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (37979393/50000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2047876743/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (35/64) (649/640) (2983539/8388608) (37979393/50000000) (2047876743/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (319/320) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (724209/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (724209/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1427/2048) (6415/1048576) (by norm_num) hx2
  have hc2 : (1907434609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7708404129/10000000000) := cos_encl2 _ (1427/2048) (isub (1907434609/2500000000) (7708404129/10000000000) (imul_nn (3834499761/5000000000) (7669143043/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-19630543/5000000000) (19630543/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6370456687/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464413671/10000000000) := sin_encl2 _ (1427/2048) (iadd (6370456687/10000000000) (6464413671/10000000000) (imul_nn (641737513/1000000000) (1604373807/2500000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-46918443/10000000000) (46918443/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5166306473/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5276413033/10000000000) := imul_nn (5166306473/10000000000) (5276413033/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (862722409/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (884979977/2000000000) := imul_nn (862722409/2000000000) (884979977/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15166306473/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15276413033/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (862722409/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (884979977/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (1148109/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1168179/1048576) := imul_nn (1148109/1048576) (1168179/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1131/1024) (10035/1048576) (by norm_num) hx3
  have hc3 : (220509561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (91627293/200000000) := cos_encl2 _ (1131/1024) (isub (220509561/500000000) (91627293/200000000) (imul_nn (4495674993/10000000000) (4495880877/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-85483773/10000000000) (85483773/10000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1111115603/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8975386127/10000000000) := sin_encl2 _ (1131/1024) (iadd (1111115603/1250000000) (8975386127/10000000000) (imul_nn (1116493869/1250000000) (8932359999/10000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-2689133/625000000) (2689133/625000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1188629807/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (62807183/250000000) := imul_nn (1188629807/5000000000) (62807183/250000000) hp3 hc3 (by norm_num)
  have hi3 : (2395733081/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1230460271/2500000000) := imul_nn (2395733081/5000000000) (1230460271/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17543566087/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17788700353/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9105078207/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9346740969/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (362273/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (368607/262144) := imul_nn (362273/262144) (368607/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2855/2048) (3167/262144) (by norm_num) hx4
  have hc4 : (1639286963/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1877273663/10000000000) := cos_encl2 _ (2855/2048) (isub (1639286963/10000000000) (1877273663/10000000000) (imul_nn (1758216153/10000000000) (1758344473/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-11892919/1000000000) (11892919/1000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9822236297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9865440333/10000000000) := sin_encl2 _ (2855/2048) (iadd (9822236297/10000000000) (9865440333/10000000000) (imul_nn (4921739557/5000000000) (2461049379/2500000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-21242817/10000000000) (21242817/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (375808073/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (879581631/10000000000) := imul_nn (375808073/5000000000) (879581631/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2251756881/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2311186767/5000000000) := imul_nn (2251756881/5000000000) (2311186767/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18295182233/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (145845953/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13608591969/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13969114503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5 : (1682185/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1682185/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1657/1024) (14583/1048576) (by norm_num) hx5
  have hc5 : (-612418581/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-167268059/5000000000) := cos_encl2 _ (1657/1024) (isub (-612418581/10000000000) (-167268059/5000000000) (imul_py (-236750123/5000000000) (-473454453/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-27783667/2000000000) (27783667/2000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9995368759/10000000000) := sin_encl2 _ (1657/1024) (iadd (9981232413/10000000000) (9995368759/10000000000) (imul_nn (4993908793/5000000000) (4994391793/5000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-6585173/10000000000) (6585173/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-253979861/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-67646013/5000000000) := imul_px (-253979861/10000000000) (-67646013/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4036578067/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1036310149/2500000000) := imul_nn (4036578067/10000000000) (1036310149/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4510300593/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9266494979/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4411292509/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18114355099/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6 : (468231/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (476409/262144) := imul_nn (468231/262144) (476409/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1845/1024) (4089/262144) (by norm_num) hx6
  have hc6 : (-2440976961/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-534254061/2500000000) := cos_encl2 _ (1845/1024) (isub (-2440976961/10000000000) (-534254061/2500000000) (imul_py (-572283961/2500000000) (-2288857361/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-151841117/10000000000) (151841117/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (606098539/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9770174101/10000000000) := sin_encl2 _ (1845/1024) (iadd (606098539/625000000) (9770174101/10000000000) (imul_nn (4866641623/5000000000) (9734467479/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-17853311/5000000000) (17853311/5000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-916246597/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-24375167/312500000) := imul_px (-916246597/10000000000) (-24375167/312500000) hp6 hc6 (by norm_num)
  have hi6 : (3539590127/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (916834623/2500000000) := imul_nn (3539590127/10000000000) (916834623/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (684998231/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8876492307/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21184760163/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21781693591/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7 : (2034039/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2069129/1048576) := imul_nn (2034039/1048576) (2069129/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4007/2048) (17545/1048576) (by norm_num) hx7
  have hc7 : (-3917537139/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1803478271/5000000000) := cos_encl2 _ (4007/2048) (isub (-3917537139/10000000000) (-1803478271/5000000000) (imul_py (-1881255093/5000000000) (-752396699/2000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-155026953/10000000000) (155026953/10000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1840185111/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1865626559/2000000000) := sin_encl2 _ (4007/2048) (iadd (1840185111/2000000000) (1865626559/2000000000) (imul_nn (578992543/625000000) (4632588831/5000000000) pt39.2 hd7.1 (by norm_num)) (imul_nx (-62955133/10000000000) (62955133/10000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-13516067/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-241436591/2000000000) := imul_px (-13516067/100000000) (-241436591/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3079382957/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1609170039/5000000000) := imul_nn (3079382957/10000000000) (1609170039/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (630933963/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16545801659/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (303301789/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25000033669/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-7497316377/10000000000) (-345042011/500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (3023539709/1250000000) (25351596643/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-94612469/100000000) (-1690056137/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1445950879/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (5000237869/5000000000) := iadd (1445950879/2000000000) (5000237869/5000000000) (iadd (3338200259/2000000000) (18450756423/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15724057359/10000000000) (3355695399/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11328140257/10000000000) (-2123112523/2000000000) hM hI7 (by norm_num)
  have f3 := icmul (21555680699/10000000000) (11264190273/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (952809857/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6550936553/10000000000) := isub (952809857/2500000000) (6550936553/10000000000) (isub (13169809987/5000000000) (7026654313/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1445950879/2000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (952809857/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (35/64) (9/16) (649/640) (5788381/16777216) (1445950879/2000000000) (952809857/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (649/640) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371833/524288) := imul_nn (368519/524288) (371833/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (723/1024) (1657/524288) (by norm_num) hx2
  have hc2 : (7588732213/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3814891443/5000000000) := cos_encl2 _ (723/1024) (isub (7588732213/10000000000) (3814891443/5000000000) (imul_nn (7609238547/10000000000) (951159569/1250000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-10253167/5000000000) (10253167/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1616071491/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256208127/5000000000) := sin_encl2 _ (723/1024) (iadd (1616071491/2500000000) (3256208127/5000000000) (imul_nn (3244167453/5000000000) (405522957/625000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-12024471/5000000000) (12024471/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2597247591/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5279467101/10000000000) := imul_nn (2597247591/5000000000) (5279467101/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2212405271/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4506299573/10000000000) := imul_nn (2212405271/5000000000) (4506299573/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7597247591/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15279467101/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2212405271/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4506299573/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (583953/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (583953/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2291/2048) (2543/524288) (by norm_num) hx3
  have hc3 : (4325269527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (882516121/2000000000) := cos_encl2 _ (2291/2048) (isub (4325269527/10000000000) (882516121/2000000000) (imul_nn (4368899369/10000000000) (4368950763/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-21814921/5000000000) (21814921/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1121728479/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4508157927/5000000000) := sin_encl2 _ (2291/2048) (iadd (1121728479/1250000000) (4508157927/5000000000) (imul_nn (8995018937/10000000000) (8995124749/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-4238221/2000000000) (4238221/2000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1185925451/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (98465049/400000000) := imul_nn (1185925451/5000000000) (98465049/400000000) hp3 hc3 (by norm_num)
  have hi3 : (984196777/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5029891019/10000000000) := imul_nn (984196777/2000000000) (5029891019/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4391586521/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8870546663/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9345794427/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (74501489/78125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1473815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1473815/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2891/2048) (6377/1048576) (by norm_num) hx4
  have hc4 : (1524962889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8225431/50000000) := cos_encl2 _ (2891/2048) (isub (1524962889/10000000000) (8225431/50000000) (imul_nn (49531559/312500000) (1585039201/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-60046999/10000000000) (60046999/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863761343/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395328921/400000000) := sin_encl2 _ (2891/2048) (iadd (9863761343/10000000000) (395328921/400000000) (imul_nn (1234175111/1250000000) (246839587/250000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-1927909/2000000000) (1927909/2000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (714508767/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (787670213/10000000000) := imul_nn (714508767/10000000000) (787670213/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1155395979/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (946420969/2000000000) := imul_nn (1155395979/2500000000) (946420969/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18280854851/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18528763539/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13967378343/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14268295437/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (863109/524288) := imul_nn (855675/524288) (863109/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3357/2048) (3717/524288) (by norm_num) hx5
  have hc5 : (-188459113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358197/10000000000) := cos_encl2 _ (3357/2048) (isub (-188459113/2500000000) (-612358197/10000000000) (imul_py (-683105909/10000000000) (-34154437/500000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-70730543/10000000000) (70730543/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492886837/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247685499/1250000000) := sin_encl2 _ (3357/2048) (iadd (2492886837/2500000000) (1247685499/1250000000) (imul_nn (4988195153/5000000000) (4988320517/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-2421479/5000000000) (2421479/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-20036851/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-50790927/2000000000) := imul_px (-20036851/625000000) (-50790927/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (8270717/20000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (26530623/62500000) := imul_nn (8270717/20000000) (26530623/62500000) hp5 hs5 (by norm_num)
  have hS5 : (3592053047/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2284351113/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18102736843/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18513195117/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30023/16384) := imul_nn (29769/16384) (30023/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3737/2048) (127/16384) (by norm_num) hx6
  have hc6 : (-1293470607/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218403539/5000000000) := cos_encl2 _ (3737/2048) (isub (-1293470607/5000000000) (-1218403539/5000000000) (imul_py (-2511911879/10000000000) (-2511836413/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-15005867/2000000000) (15005867/2000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4829806561/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9698845911/10000000000) := sin_encl2 _ (3737/2048) (iadd (4829806561/5000000000) (9698845911/10000000000) (imul_nn (9679084119/10000000000) (4839687457/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-19470997/10000000000) (19470997/10000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-199721071/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-45734033/500000000) := imul_px (-199721071/2000000000) (-45734033/500000000) hp6 hc6 (by norm_num)
  have hi6 : (226614711/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (935981789/2500000000) := imul_nn (226614711/625000000) (935981789/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (424041497/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4340032061/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21728572219/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22257122273/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (258591/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (260833/131072) := imul_nn (258591/131072) (260833/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2029/1024) (1121/131072) (by norm_num) hx7
  have hc7 : (-508807439/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3913483333/10000000000) := cos_encl2 _ (2029/1024) (isub (-508807439/1250000000) (-3913483333/10000000000) (imul_py (-499005553/1250000000) (-3991898421/10000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-4900943/625000000) (4900943/625000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9134141889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1840552309/2000000000) := sin_encl2 _ (2029/1024) (iadd (9134141889/10000000000) (1840552309/2000000000) (imul_nn (4584142027/5000000000) (458430969/500000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-6828433/2000000000) (6828433/2000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1447722281/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1350206911/10000000000) := imul_px (-1447722281/10000000000) (-1350206911/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (31514077/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3273105381/10000000000) := imul_nn (31514077/100000000) (3273105381/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15513937599/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16009921333/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24879979919/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12765113827/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8 : (2211115/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2229973/1048576) := imul_nn (2211115/1048576) (2229973/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4337/2048) (9429/1048576) (by norm_num) hx8
  have hc8 : (-82453913/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2561613129/5000000000) := cos_encl2 _ (4337/2048) (isub (-82453913/156250000) (-2561613129/5000000000) (imul_py (-1300060867/2500000000) (-2600016611/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-19201741/2500000000) (19201741/2500000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4247203721/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8588275983/10000000000) := sin_encl2 _ (4337/2048) (iadd (4247203721/5000000000) (8588275983/10000000000) (imul_nn (4270584523/5000000000) (8541514379/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-11690401/2500000000) (11690401/2500000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1748335983/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-164310747/1000000000) := imul_px (-1748335983/10000000000) (-164310747/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (544860743/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (355671983/1250000000) := imul_nn (544860743/2000000000) (355671983/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (860350101/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14366813863/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13802141817/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14187801759/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-6734443999/10000000000) (-779692279/1250000000) hM hS8 (by norm_num)
  have e2 := imul_nn (3499058609/1250000000) (14509244143/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1748335983/1250000000) (-164310747/125000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7271337009/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4818045147/5000000000) := iadd (7271337009/10000000000) (4818045147/5000000000) (iadd (21258024873/10000000000) (11390475027/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3489795097/2500000000) (1469231199/1000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-266021283/200000000) (-12508191021/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (544860743/250000000) (355671983/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3704364497/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (309947321/500000000) := isub (3704364497/10000000000) (309947321/500000000) (isub (26467371409/10000000000) (1399668807/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7271337009/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3704364497/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (17/32) (35/64) (1309/1280) (347403/1048576) (7271337009/10000000000) (3704364497/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (187427/262144) := imul_nn (185821/262144) (187427/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (729/1024) (803/262144) (by norm_num) hx2
  have hc2 : (1887770359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3795569891/5000000000) := cos_encl2 _ (729/1024) (isub (1887770359/2500000000) (3795569891/5000000000) (imul_nn (473193303/625000000) (757112837/1000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-5002853/2500000000) (5002853/2500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (406851171/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6556033177/10000000000) := sin_encl2 _ (729/1024) (iadd (406851171/625000000) (6556033177/10000000000) (imul_nn (6532810631/10000000000) (3266420641/5000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-4638379/2000000000) (4638379/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1033744637/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5129617/9765625) := imul_nn (1033744637/2000000000) (5129617/9765625) hp2 hc2 (by norm_num)
  have hi2 : (556980109/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (181459221/400000000) := imul_nn (556980109/1250000000) (181459221/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3033744637/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14895242/9765625) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (556980109/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (181459221/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1188387/1048576) := imul_nn (1178077/1048576) (1188387/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2311/2048) (5155/1048576) (by norm_num) hx3
  have hc3 : (4236419691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325330211/10000000000) := cos_encl2 _ (2311/2048) (isub (4236419691/10000000000) (4325330211/10000000000) (imul_nn (1070212271/2500000000) (2140450409/5000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-44429393/10000000000) (44429393/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2254051437/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1811681283/2000000000) := sin_encl2 _ (2311/2048) (iadd (2254051437/2500000000) (1811681283/2000000000) (imul_nn (361490059/400000000) (564835043/625000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-21045727/10000000000) (21045727/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2323128259/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (482590449/2000000000) := imul_nn (2323128259/10000000000) (482590449/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (494422269/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5053371889/10000000000) := imul_nn (494422269/1000000000) (5053371889/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4372962861/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17665680053/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4700031781/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4794926207/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (187427/131072) := imul_nn (185821/131072) (187427/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (729/512) (803/131072) (by norm_num) hx4
  have hc4 : (10966921/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1525000547/10000000000) := cos_encl2 _ (729/512) (isub (10966921/78125000) (1525000547/10000000000) (imul_nn (366092369/2500000000) (1464396959/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-15150897/2500000000) (15150897/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4941519431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901167481/10000000000) := sin_encl2 _ (729/512) (iadd (4941519431/5000000000) (9901167481/10000000000) (imul_nn (197840207/200000000) (9892195993/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-280359/312500000) (280359/312500000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (657722913/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (730172987/10000000000) := imul_nn (657722913/10000000000) (730172987/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2315308119/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4740696683/10000000000) := imul_nn (2315308119/5000000000) (4740696683/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18149574357/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (229948163/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (70153399/50000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14330549097/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740387/1048576) := imul_nn (1725853/1048576) (1740387/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3385/2048) (7267/1048576) (by norm_num) hx5
  have hc5 : (-888507649/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069417/2000000000) := cos_encl2 _ (3385/2048) (isub (-888507649/10000000000) (-150069417/2000000000) (imul_py (-819437207/10000000000) (-819417527/10000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-34535221/5000000000) (34535221/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490112813/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9972048571/10000000000) := sin_encl2 _ (3385/2048) (iadd (2490112813/2500000000) (9972048571/10000000000) (imul_nn (31144157/31250000) (9966369583/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-1419747/2500000000) (1419747/2500000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-188931117/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-311180811/10000000000) := imul_px (-188931117/5000000000) (-311180811/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4130756773/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (132527719/312500000) := imul_nn (4130756773/10000000000) (132527719/312500000) hp5 hs5 (by norm_num)
  have hS5 : (17771712123/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18084672229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18161436573/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3714287221/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1920923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1920923/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (471/256) (8293/1048576) (by norm_num) hx6
  have hc6 : (-1367187739/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-258180639/1000000000) := cos_encl2 _ (471/256) (isub (-1367187739/5000000000) (-258180639/1000000000) (imul_py (-2658132501/10000000000) (-2658049367/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-76242977/10000000000) (76242977/10000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480946061/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2415317027/2500000000) := sin_encl2 _ (471/256) (iadd (480946061/500000000) (2415317027/2500000000) (imul_nn (1927988783/2000000000) (9640245413/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-4204539/2000000000) (4204539/2000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-211103521/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-969107647/10000000000) := imul_px (-211103521/2000000000) (-969107647/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3610561251/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (745884291/2000000000) := imul_nn (3610561251/10000000000) (745884291/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (8358097259/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8557782291/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (170093733/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (557521439/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2086663/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104569/1048576) := imul_nn (2086663/1048576) (2104569/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4093/2048) (8953/1048576) (by norm_num) hx7
  have hc7 : (-4225834137/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-254393931/625000000) := cos_encl2 _ (4093/2048) (isub (-4225834137/10000000000) (-254393931/625000000) (imul_py (-4148144119/10000000000) (-2073996457/5000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-38845009/5000000000) (38845009/5000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4531655433/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (570904893/625000000) := sin_encl2 _ (4093/2048) (iadd (4531655433/5000000000) (570904893/625000000) (imul_nn (4549364371/5000000000) (2274765103/2500000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-8854469/2500000000) (8854469/2500000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-375745921/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1404311871/10000000000) := imul_px (-375745921/2500000000) (-1404311871/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1563484999/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1624409689/5000000000) := imul_nn (1563484999/5000000000) (1624409689/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7606605417/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15711252711/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12449483911/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12774838469/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8 : (139335/65536) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (140537/65536) := imul_nn (139335/65536) (140537/65536) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4373/2048) (601/65536) (by norm_num) hx8
  have hc8 : (-5427056043/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5271871311/10000000000) := cos_encl2 _ (4373/2048) (isub (-5427056043/10000000000) (-5271871311/10000000000) (imul_py (-5349576151/10000000000) (-5349351203/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-19369973/2500000000) (19369973/2500000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (209984381/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8497847429/10000000000) := sin_encl2 _ (4373/2048) (iadd (209984381/250000000) (8497847429/10000000000) (imul_nn (8448433701/10000000000) (1056098621/1250000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-49058461/10000000000) (49058461/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-5618857/31250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-338156103/2000000000) := imul_px (-5618857/31250000) (-338156103/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (67345631/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2815416041/10000000000) := imul_nn (67345631/250000000) (2815416041/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6707588297/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3505118049/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13796396531/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28365092979/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (588987/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (593989/262144) := imul_nn (588987/262144) (593989/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4621/2048) (2501/262144) (by norm_num) hx9
  have hc9 : (-3202424681/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3128430007/5000000000) := cos_encl2 _ (4621/2048) (isub (-3202424681/5000000000) (-3128430007/5000000000) (imul_py (-3165499377/5000000000) (-3165355311/5000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-4615663/625000000) (4615663/625000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679947633/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3900551221/5000000000) := sin_encl2 _ (4621/2048) (iadd (7679947633/10000000000) (3900551221/5000000000) (imul_nn (7740348893/10000000000) (3870350591/5000000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-3020063/500000000) (3020063/500000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-996638727/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-58796961/312500000) := imul_px (-996638727/5000000000) (-58796961/312500000) hp9 hc9 (by norm_num)
  have hi9 : (2309439971/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (606952667/2500000000) := imul_nn (2309439971/10000000000) (606952667/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (571094957/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3034742361/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29902233033/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30792903647/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp62 rp63 h1 h2
  have hx10 : (2469137/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2490095/1048576) := imul_nn (2469137/1048576) (2490095/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4843/2048) (10479/1048576) (by norm_num) hx10
  have hc10 : (-1800333927/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-706086317/1000000000) := cos_encl2 _ (4843/2048) (isub (-1800333927/2500000000) (-706086317/1000000000) (imul_py (-1782819373/2500000000) (-3565460693/5000000000) pt61.1 hd10.1 (by norm_num)) (imul_px (-8757277/1250000000) (8757277/1250000000) pt61.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6938724161/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (708160783/1000000000) := sin_encl2 _ (4843/2048) (iadd (6938724161/10000000000) (708160783/1000000000) (imul_nn (3504995481/5000000000) (7010341029/10000000000) pt61.2 hd10.1 (by norm_num)) (imul_nx (-71266801/10000000000) (71266801/10000000000) pt61.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2119157511/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2004391509/10000000000) := imul_px (-2119157511/10000000000) (-2004391509/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (30776867/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2083924849/10000000000) := imul_nn (30776867/156250000) (2083924849/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (9302741629/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2026915587/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31871952521/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2054801781/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-296911463/625000000) (-5269131/12500000) hM hS10 (by norm_num)
  have e2 := imul_nn (6518810289/2000000000) (33904229387/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2119157511/1000000000) (-2004391509/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6651892927/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9645009497/10000000000) := iadd (6651892927/10000000000) (9645009497/10000000000) (iadd (27843468037/10000000000) (29688924587/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9513506869/10000000000) (1306410437/1250000000) hT hS10 (by norm_num)
  have f2 := imul_py (-7705506679/5000000000) (-7220989243/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (30776867/15625000) (2083924849/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (623247373/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (3082550987/5000000000) := isub (623247373/2000000000) (3082550987/5000000000) (isub (4791097071/2000000000) (12931148427/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6651892927/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (623247373/2000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (17/32) (35/64) (33/32) (4937079/16777216) (6651892927/10000000000) (623247373/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (649/640) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371833/524288) := imul_nn (368519/524288) (371833/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (723/1024) (1657/524288) (by norm_num) hx2
  have hc2 : (7588732213/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3814891443/5000000000) := cos_encl2 _ (723/1024) (isub (7588732213/10000000000) (3814891443/5000000000) (imul_nn (7609238547/10000000000) (951159569/1250000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-10253167/5000000000) (10253167/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1616071491/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256208127/5000000000) := sin_encl2 _ (723/1024) (iadd (1616071491/2500000000) (3256208127/5000000000) (imul_nn (3244167453/5000000000) (405522957/625000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-12024471/5000000000) (12024471/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1284635007/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2611298343/5000000000) := imul_nn (1284635007/2500000000) (2611298343/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2188573219/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2228878859/5000000000) := imul_nn (2188573219/5000000000) (2228878859/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3784635007/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7611298343/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2188573219/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2228878859/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (583953/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (583953/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2291/2048) (2543/524288) (by norm_num) hx3
  have hc3 : (4325269527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (882516121/2000000000) := cos_encl2 _ (2291/2048) (isub (4325269527/10000000000) (882516121/2000000000) (imul_nn (4368899369/10000000000) (4368950763/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-21814921/5000000000) (21814921/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1121728479/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4508157927/5000000000) := sin_encl2 _ (2291/2048) (iadd (1121728479/1250000000) (4508157927/5000000000) (imul_nn (8995018937/10000000000) (8995124749/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-4238221/2000000000) (4238221/2000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1165741807/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2419731051/10000000000) := imul_nn (1165741807/5000000000) (2419731051/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4837232089/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4944285757/10000000000) := imul_nn (4837232089/10000000000) (4944285757/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8735011821/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17642327737/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9214378527/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (376081739/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1473815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1473815/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2891/2048) (6377/1048576) (by norm_num) hx4
  have hc4 : (1524962889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8225431/50000000) := cos_encl2 _ (2891/2048) (isub (1524962889/10000000000) (8225431/50000000) (imul_nn (49531559/312500000) (1585039201/10000000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-60046999/10000000000) (60046999/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863761343/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395328921/400000000) := sin_encl2 _ (2891/2048) (iadd (9863761343/10000000000) (395328921/400000000) (imul_nn (1234175111/1250000000) (246839587/250000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-1927909/2000000000) (1927909/2000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (87399793/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (192698011/2500000000) := imul_nn (87399793/1250000000) (192698011/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2261276537/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (72354773/156250000) := imul_nn (2261276537/5000000000) (72354773/156250000) hp4 hs4 (by norm_num)
  have hS4 : (9084610993/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18413119781/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13736931601/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14032748947/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (863109/524288) := imul_nn (855675/524288) (863109/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3357/2048) (3717/524288) (by norm_num) hx5
  have hc5 : (-188459113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358197/10000000000) := cos_encl2 _ (3357/2048) (isub (-188459113/2500000000) (-612358197/10000000000) (imul_py (-683105909/10000000000) (-34154437/500000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-70730543/10000000000) (70730543/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492886837/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247685499/1250000000) := sin_encl2 _ (3357/2048) (iadd (2492886837/2500000000) (1247685499/1250000000) (imul_nn (4988195153/5000000000) (4988320517/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-2421479/5000000000) (2421479/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-78157033/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-123823971/5000000000) := imul_px (-78157033/2500000000) (-123823971/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (252041329/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4139482359/10000000000) := imul_nn (252041329/625000000) (4139482359/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8928296927/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18165471839/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3553918573/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9086115653/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30023/16384) := imul_nn (29769/16384) (30023/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3737/2048) (127/16384) (by norm_num) hx6
  have hc6 : (-1293470607/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218403539/5000000000) := cos_encl2 _ (3737/2048) (isub (-1293470607/5000000000) (-1218403539/5000000000) (imul_py (-2511911879/10000000000) (-2511836413/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-15005867/2000000000) (15005867/2000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4829806561/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9698845911/10000000000) := sin_encl2 _ (3737/2048) (iadd (4829806561/5000000000) (9698845911/10000000000) (imul_nn (9679084119/10000000000) (4839687457/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-19470997/10000000000) (19470997/10000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-242758957/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-177885643/2000000000) := imul_px (-242758957/2500000000) (-177885643/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (881433387/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (36405647/100000000) := imul_nn (881433387/2500000000) (36405647/100000000) hp6 hs6 (by norm_num)
  have hS6 : (8442779013/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2159505453/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21295326413/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10906398003/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1957051817/2500000000) (-1846857909/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1079739597/500000000) (11153496083/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-728276871/1250000000) (-533656929/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (992546213/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (239574781/250000000) := iadd (992546213/1250000000) (239574781/250000000) (iadd (430205771/312500000) (1491956053/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3424602237/2000000000) (4416863497/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9883923191/10000000000) (-1863341061/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (2644300161/1250000000) (109216941/50000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (459632829/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6396975891/10000000000) := isub (459632829/1000000000) (6396975891/10000000000) (isub (2643971649/1000000000) (27551377179/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (992546213/1250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (459632829/1000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (35/64) (9/16) (1309/1280) (3148753/8388608) (992546213/1250000000) (459632829/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (187427/262144) := imul_nn (185821/262144) (187427/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (729/1024) (803/262144) (by norm_num) hx2
  have hc2 : (1887770359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3795569891/5000000000) := cos_encl2 _ (729/1024) (isub (1887770359/2500000000) (3795569891/5000000000) (imul_nn (473193303/625000000) (757112837/1000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-5002853/2500000000) (5002853/2500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (406851171/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6556033177/10000000000) := sin_encl2 _ (729/1024) (iadd (406851171/625000000) (6556033177/10000000000) (imul_nn (6532810631/10000000000) (3266420641/5000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-4638379/2000000000) (4638379/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (319565353/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5196145429/10000000000) := imul_nn (319565353/625000000) (5196145429/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4407842509/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (112190339/250000000) := imul_nn (4407842509/10000000000) (112190339/250000000) hp2 hs2 (by norm_num)
  have hS2 : (944565353/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15196145429/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4407842509/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (112190339/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1188387/1048576) := imul_nn (1178077/1048576) (1188387/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2311/2048) (5155/1048576) (by norm_num) hx3
  have hc3 : (4236419691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325330211/10000000000) := cos_encl2 _ (2311/2048) (isub (4236419691/10000000000) (4325330211/10000000000) (imul_nn (1070212271/2500000000) (2140450409/5000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-44429393/10000000000) (44429393/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2254051437/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1811681283/2000000000) := sin_encl2 _ (2311/2048) (iadd (2254051437/2500000000) (1811681283/2000000000) (imul_nn (361490059/400000000) (564835043/625000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-21045727/10000000000) (21045727/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2283590197/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2371885469/10000000000) := imul_nn (2283590197/10000000000) (2371885469/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2430037693/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4967366999/10000000000) := imul_nn (2430037693/5000000000) (4967366999/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3479327169/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8784015449/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1853583579/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9454980559/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (187427/131072) := imul_nn (185821/131072) (187427/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (729/512) (803/131072) (by norm_num) hx4
  have hc4 : (10966921/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1525000547/10000000000) := cos_encl2 _ (729/512) (isub (10966921/78125000) (1525000547/10000000000) (imul_nn (366092369/2500000000) (1464396959/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-15150897/2500000000) (15150897/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4941519431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901167481/10000000000) := sin_encl2 _ (729/512) (iadd (4941519431/5000000000) (9901167481/10000000000) (imul_nn (197840207/200000000) (9892195993/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-280359/312500000) (280359/312500000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (160907323/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (714526867/10000000000) := imul_nn (160907323/2500000000) (714526867/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1132847963/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1159778301/2500000000) := imul_nn (1132847963/2500000000) (1159778301/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (18040265137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3656511553/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13799309747/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14094093763/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740387/1048576) := imul_nn (1725853/1048576) (1740387/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3385/2048) (7267/1048576) (by norm_num) hx5
  have hc5 : (-888507649/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069417/2000000000) := cos_encl2 _ (3385/2048) (isub (-888507649/10000000000) (-150069417/2000000000) (imul_py (-819437207/10000000000) (-819417527/10000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-34535221/5000000000) (34535221/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490112813/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9972048571/10000000000) := sin_encl2 _ (3385/2048) (iadd (2490112813/2500000000) (9972048571/10000000000) (imul_nn (31144157/31250000) (9966369583/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-1419747/2500000000) (1419747/2500000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-368478449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-151726483/5000000000) := imul_px (-368478449/10000000000) (-151726483/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4028173817/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2067784669/5000000000) := imul_nn (4028173817/10000000000) (2067784669/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (276121667/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17979104799/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4456870891/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18229663101/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6 : (1920923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1920923/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (471/256) (8293/1048576) (by norm_num) hx6
  have hc6 : (-1367187739/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-258180639/1000000000) := cos_encl2 _ (471/256) (isub (-1367187739/5000000000) (-258180639/1000000000) (imul_py (-2658132501/10000000000) (-2658049367/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-76242977/10000000000) (76242977/10000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480946061/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2415317027/2500000000) := sin_encl2 _ (471/256) (iadd (480946061/500000000) (2415317027/2500000000) (imul_nn (1927988783/2000000000) (9640245413/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-4204539/2000000000) (4204539/2000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1026376843/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-188470517/2000000000) := imul_px (-1026376843/10000000000) (-188470517/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (351088111/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3626459473/10000000000) := imul_nn (351088111/1000000000) (3626459473/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3329081969/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8518376107/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10669182337/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10928061287/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-7719778347/10000000000) (-7282366807/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10910905999/5000000000) (4507825281/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3079130529/5000000000) (-565411551/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7943772593/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1200330511/1250000000) := iadd (7943772593/10000000000) (1200330511/1250000000) (iadd (14102033651/10000000000) (7628379799/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17022532411/10000000000) (17569150721/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4951777771/5000000000) (-583470909/625000000) hM hI6 (by norm_num)
  have f3 := icmul (1053264333/500000000) (10879378419/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4599310117/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6407419603/10000000000) := isub (4599310117/10000000000) (6407419603/10000000000) (isub (5271613391/2000000000) (27472706263/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7943772593/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4599310117/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (35/64) (9/16) (33/32) (3148753/8388608) (7943772593/10000000000) (4599310117/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (319/320) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  rcases le_total t (649/640) with g1 | g1
  · 
    rcases le_total σ (35/64) with g2 | g2
    · 
      rcases le_total t (1287/1280) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (35/64) with g4 | g4
    · 
      rcases le_total t (1309/1280) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (1309/1280) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (319/320) ≤ |s.im| → |s.im| ≤ (33/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c27
end EM

#print axioms EM.RB_T110_c27.zeta_ne_zero_rect
