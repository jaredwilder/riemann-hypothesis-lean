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

namespace RB_T110_c31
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

theorem pt0 : ((7464884561/10000000000) ≤ Real.cos (1491/2048) ∧ Real.cos (1491/2048) ≤ (3732442281/5000000000)) ∧ ((3326991827/5000000000) ≤ Real.sin (1491/2048) ∧ Real.sin (1491/2048) ≤ (1330796731/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2022808247/5000000000) ≤ Real.cos (591/512) ∧ Real.cos (591/512) ≤ (809123299/2000000000)) ∧ ((9145107281/10000000000) ≤ Real.sin (591/512) ∧ Real.sin (591/512) ≤ (4572553641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((570024731/5000000000) ≤ Real.cos (2983/2048) ∧ Real.cos (2983/2048) ≤ (1140049463/10000000000)) ∧ ((9934801821/10000000000) ≤ Real.sin (2983/2048) ∧ Real.sin (2983/2048) ≤ (4967400911/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-149791217/1250000000) ≤ Real.cos (3463/2048) ∧ Real.cos (3463/2048) ≤ (-239665947/2000000000)) ∧ ((1240992583/1250000000) ≤ Real.sin (3463/2048) ∧ Real.sin (3463/2048) ≤ (1985588133/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3065133427/10000000000) ≤ Real.cos (3855/2048) ∧ Real.cos (3855/2048) ≤ (-1532566713/5000000000)) ∧ ((4759331809/5000000000) ≤ Real.sin (3855/2048) ∧ Real.sin (3855/2048) ≤ (9518663619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-570157693/1250000000) ≤ Real.cos (4187/2048) ∧ Real.cos (4187/2048) ≤ (-4561261543/10000000000)) ∧ ((8899151259/10000000000) ≤ Real.sin (4187/2048) ∧ Real.sin (4187/2048) ≤ (444957563/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6726597437/10000000000) ≤ Real.cos (591/256) ∧ Real.cos (591/256) ≤ (-1681649359/2500000000)) ∧ ((7399519371/10000000000) ≤ Real.sin (591/256) ∧ Real.sin (591/256) ≤ (1849879843/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3750287403/5000000000) ≤ Real.cos (2477/1024) ∧ Real.cos (2477/1024) ≤ (-1500114961/2000000000)) ∧ ((1653431613/2500000000) ≤ Real.sin (2477/1024) ∧ Real.sin (2477/1024) ≤ (6613726453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8123943563/10000000000) ≤ Real.cos (5159/2048) ∧ Real.cos (5159/2048) ≤ (-4061971781/5000000000)) ∧ ((5694418/9765625) ≤ Real.sin (5159/2048) ∧ Real.sin (5159/2048) ≤ (5831084033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2156065639/2500000000) ≤ Real.cos (5347/2048) ∧ Real.cos (5347/2048) ≤ (-1724852511/2000000000)) ∧ ((202473091/400000000) ≤ Real.sin (5347/2048) ∧ Real.sin (5347/2048) ≤ (1265456819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9564006501/10000000000) ≤ Real.cos (5827/2048) ∧ Real.cos (5827/2048) ≤ (-19128013/20000000)) ∧ ((2920578651/10000000000) ≤ Real.sin (5827/2048) ∧ Real.sin (5827/2048) ≤ (730144663/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1948011489/2000000000) ≤ Real.cos (2983/1024) ∧ Real.cos (2983/1024) ≤ (-2435014361/2500000000)) ∧ ((453046619/2000000000) ≤ Real.sin (2983/1024) ∧ Real.sin (2983/1024) ≤ (283154137/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4932067011/5000000000) ≤ Real.cos (381/128) ∧ Real.cos (381/128) ≤ (-9864134021/10000000000)) ∧ ((1642820749/10000000000) ≤ Real.sin (381/128) ∧ Real.sin (381/128) ≤ (6571283/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((7445358461/10000000000) ≤ Real.cos (1497/2048) ∧ Real.cos (1497/2048) ≤ (3722679231/5000000000)) ∧ ((3337912423/5000000000) ≤ Real.sin (1497/2048) ∧ Real.sin (1497/2048) ≤ (6675824847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((4005389099/10000000000) ≤ Real.cos (2373/2048) ∧ Real.cos (2373/2048) ≤ (40053891/100000000)) ∧ ((9162797507/10000000000) ≤ Real.sin (2373/2048) ∧ Real.sin (2373/2048) ≤ (2290699377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((8451707/78125000) ≤ Real.cos (2995/2048) ∧ Real.cos (2995/2048) ≤ (1081818497/10000000000)) ∧ ((4970655609/5000000000) ≤ Real.sin (2995/2048) ∧ Real.sin (2995/2048) ≤ (9941311219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-1266167991/10000000000) ≤ Real.cos (3477/2048) ∧ Real.cos (3477/2048) ≤ (-126616799/1000000000)) ∧ ((1983903411/2000000000) ≤ Real.sin (3477/2048) ∧ Real.sin (3477/2048) ≤ (77496227/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-313940369/1000000000) ≤ Real.cos (3871/2048) ∧ Real.cos (3871/2048) ≤ (-3139403689/10000000000)) ∧ ((4747213511/5000000000) ≤ Real.sin (3871/2048) ∧ Real.sin (3871/2048) ≤ (9494427023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-2317486731/5000000000) ≤ Real.cos (1051/512) ∧ Real.cos (1051/512) ≤ (-4634973461/10000000000)) ∧ ((276905721/312500000) ≤ Real.sin (1051/512) ∧ Real.sin (1051/512) ≤ (8860983073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-1166238519/2000000000) ≤ Real.cos (1123/512) ∧ Real.cos (1123/512) ≤ (-2915596297/5000000000)) ∧ ((4061932819/5000000000) ≤ Real.sin (1123/512) ∧ Real.sin (1123/512) ≤ (8123865639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-6794954863/10000000000) ≤ Real.cos (4747/2048) ∧ Real.cos (4747/2048) ≤ (-3397477431/5000000000)) ∧ ((7336796877/10000000000) ≤ Real.sin (4747/2048) ∧ Real.sin (4747/2048) ≤ (3668398439/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-7567995837/10000000000) ≤ Real.cos (4975/2048) ∧ Real.cos (4975/2048) ≤ (-1891998959/2500000000)) ∧ ((6536469919/10000000000) ≤ Real.sin (4975/2048) ∧ Real.sin (4975/2048) ≤ (40852937/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-4091653411/5000000000) ≤ Real.cos (1295/512) ∧ Real.cos (1295/512) ≤ (-8183306821/10000000000)) ∧ ((5747476791/10000000000) ≤ Real.sin (1295/512) ∧ Real.sin (1295/512) ≤ (718434599/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1873268197/2000000000) ≤ Real.cos (5701/2048) ∧ Real.cos (5701/2048) ≤ (-1170792623/1250000000)) ∧ ((3503092429/10000000000) ≤ Real.sin (5701/2048) ∧ Real.sin (5701/2048) ≤ (350309243/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-4798101081/5000000000) ≤ Real.cos (2925/1024) ∧ Real.cos (2925/1024) ≤ (-9596202161/10000000000)) ∧ ((1406494229/5000000000) ≤ Real.sin (2925/1024) ∧ Real.sin (2925/1024) ≤ (2812988459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-9765933749/10000000000) ≤ Real.cos (2995/1024) ∧ Real.cos (2995/1024) ≤ (-2441483437/2500000000)) ∧ ((215093887/1000000000) ≤ Real.sin (2995/1024) ∧ Real.sin (2995/1024) ≤ (2150938871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-4941726281/5000000000) ≤ Real.cos (6121/2048) ∧ Real.cos (6121/2048) ≤ (-9883452561/10000000000)) ∧ ((1522289549/10000000000) ≤ Real.sin (6121/2048) ∧ Real.sin (6121/2048) ≤ (30445791/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-9957004557/10000000000) ≤ Real.cos (1561/512) ∧ Real.cos (1561/512) ≤ (-2489251139/2500000000)) ∧ ((46315771/500000000) ≤ Real.sin (1561/512) ∧ Real.sin (1561/512) ≤ (926315421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((3711248627/5000000000) ≤ Real.cos (47/64) ∧ Real.cos (47/64) ≤ (1484499451/2000000000)) ∧ ((1675308451/2500000000) ≤ Real.sin (47/64) ∧ Real.sin (47/64) ≤ (1340246761/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((3960601307/10000000000) ≤ Real.cos (2383/2048) ∧ Real.cos (2383/2048) ≤ (990150327/2500000000)) ∧ ((2295561441/2500000000) ≤ Real.sin (2383/2048) ∧ Real.sin (2383/2048) ≤ (1836449153/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((255887597/2500000000) ≤ Real.cos (3007/2048) ∧ Real.cos (3007/2048) ≤ (1023550389/10000000000)) ∧ ((2486869827/2500000000) ≤ Real.sin (3007/2048) ∧ Real.sin (3007/2048) ≤ (9947479309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1333947077/10000000000) ≤ Real.cos (3491/2048) ∧ Real.cos (3491/2048) ≤ (-333486769/2500000000)) ∧ ((9910629909/10000000000) ≤ Real.sin (3491/2048) ∧ Real.sin (3491/2048) ≤ (991062991/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-160674117/500000000) ≤ Real.cos (3887/2048) ∧ Real.cos (3887/2048) ≤ (-3213482339/10000000000)) ∧ ((4734805467/5000000000) ≤ Real.sin (3887/2048) ∧ Real.sin (3887/2048) ≤ (1893922187/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-4708366019/10000000000) ≤ Real.cos (4221/2048) ∧ Real.cos (4221/2048) ≤ (-2354183009/5000000000)) ∧ ((8822204341/10000000000) ≤ Real.sin (4221/2048) ∧ Real.sin (4221/2048) ≤ (4411102171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-5906308467/10000000000) ≤ Real.cos (4511/2048) ∧ Real.cos (4511/2048) ≤ (-2953154233/5000000000)) ∧ ((504338677/625000000) ≤ Real.sin (4511/2048) ∧ Real.sin (4511/2048) ≤ (8069418833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-6862727457/10000000000) ≤ Real.cos (2383/1024) ∧ Real.cos (2383/1024) ≤ (-214460233/312500000)) ∧ ((1818360729/2500000000) ≤ Real.sin (2383/1024) ∧ Real.sin (2383/1024) ≤ (7273442917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-7631466669/10000000000) ≤ Real.cos (4995/2048) ∧ Real.cos (4995/2048) ≤ (-1907866667/2500000000)) ∧ ((1615563301/2500000000) ≤ Real.sin (4995/2048) ∧ Real.sin (4995/2048) ≤ (1292450641/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-4122286979/5000000000) ≤ Real.cos (2601/1024) ∧ Real.cos (2601/1024) ≤ (-8244573957/10000000000)) ∧ ((1131848051/2000000000) ≤ Real.sin (2601/1024) ∧ Real.sin (2601/1024) ≤ (88425629/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-349145299/400000000) ≤ Real.cos (2695/1024) ∧ Real.cos (2695/1024) ≤ (-4364316237/5000000000)) ∧ ((4879649077/10000000000) ≤ Real.sin (2695/1024) ∧ Real.sin (2695/1024) ≤ (2439824539/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-9111229187/10000000000) ≤ Real.cos (1391/512) ∧ Real.cos (1391/512) ≤ (-4555614593/5000000000)) ∧ ((824269439/2000000000) ≤ Real.sin (1391/512) ∧ Real.sin (1391/512) ≤ (1030336799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-9406748781/10000000000) ≤ Real.cos (5725/2048) ∧ Real.cos (5725/2048) ≤ (-470337439/500000000)) ∧ ((3393092597/10000000000) ≤ Real.sin (5725/2048) ∧ Real.sin (5725/2048) ≤ (1696546299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-1925701441/2000000000) ≤ Real.cos (2937/1024) ∧ Real.cos (2937/1024) ≤ (-2407126801/2500000000)) ∧ ((2700342387/10000000000) ≤ Real.sin (2937/1024) ∧ Real.sin (2937/1024) ≤ (675085597/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-9790468921/10000000000) ≤ Real.cos (3007/1024) ∧ Real.cos (3007/1024) ≤ (-244761723/250000000)) ∧ ((2036349261/10000000000) ≤ Real.sin (3007/1024) ∧ Real.sin (3007/1024) ≤ (1018174631/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-9901298371/10000000000) ≤ Real.cos (3073/1024) ∧ Real.cos (3073/1024) ≤ (-990129837/1000000000)) ∧ ((1401531513/10000000000) ≤ Real.sin (3073/1024) ∧ Real.sin (3073/1024) ≤ (700765757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((7402832907/10000000000) ≤ Real.cos (755/1024) ∧ Real.cos (755/1024) ≤ (1850708227/2500000000)) ∧ ((1680737653/2500000000) ≤ Real.sin (755/1024) ∧ Real.sin (755/1024) ≤ (6722950613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((3915719087/10000000000) ≤ Real.cos (2393/2048) ∧ Real.cos (2393/2048) ≤ (244732443/625000000)) ∧ ((92014751/100000000) ≤ Real.sin (2393/2048) ∧ Real.sin (2393/2048) ≤ (9201475101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((965247139/10000000000) ≤ Real.cos (3019/2048) ∧ Real.cos (3019/2048) ≤ (48262357/500000000)) ∧ ((248832647/250000000) ≤ Real.sin (3019/2048) ∧ Real.sin (3019/2048) ≤ (9953305881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-1401663829/10000000000) ≤ Real.cos (3505/2048) ∧ Real.cos (3505/2048) ≤ (-350415957/2500000000)) ∧ ((247531991/250000000) ≤ Real.sin (3505/2048) ∧ Real.sin (3505/2048) ≤ (9901279641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-4781434157/10000000000) ≤ Real.cos (2119/1024) ∧ Real.cos (2119/1024) ≤ (-1195358539/2500000000)) ∧ ((8782817737/10000000000) ≤ Real.sin (2119/1024) ∧ Real.sin (2119/1024) ≤ (4391408869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-2988501029/5000000000) ≤ Real.cos (4529/2048) ∧ Real.cos (4529/2048) ≤ (-5977002057/10000000000)) ∧ ((2004299229/2500000000) ≤ Real.sin (4529/2048) ∧ Real.sin (4529/2048) ≤ (8017196917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-6933428807/10000000000) ≤ Real.cos (2393/1024) ∧ Real.cos (2393/1024) ≤ (-3466714403/5000000000)) ∧ ((56297487/78125000) ≤ Real.sin (2393/1024) ∧ Real.sin (2393/1024) ≤ (7206078337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-3847104857/5000000000) ≤ Real.cos (5015/2048) ∧ Real.cos (5015/2048) ≤ (-7694209713/10000000000)) ∧ ((1277484041/2000000000) ≤ Real.sin (5015/2048) ∧ Real.sin (5015/2048) ≤ (3193710103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-2075542209/2500000000) ≤ Real.cos (5223/2048) ∧ Real.cos (5223/2048) ≤ (-1660433767/2000000000)) ∧ ((5574405137/10000000000) ≤ Real.sin (5223/2048) ∧ Real.sin (5223/2048) ≤ (2787202569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-8780545959/10000000000) ≤ Real.cos (1353/512) ∧ Real.cos (1353/512) ≤ (-4390272979/5000000000)) ∧ ((2392802367/5000000000) ≤ Real.sin (1353/512) ∧ Real.sin (1353/512) ≤ (957120947/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-2288743733/2500000000) ≤ Real.cos (2793/1024) ∧ Real.cos (2793/1024) ≤ (-9154974931/10000000000)) ∧ ((4023236757/10000000000) ≤ Real.sin (2793/1024) ∧ Real.sin (2793/1024) ≤ (2011618379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-9444260801/10000000000) ≤ Real.cos (1437/512) ∧ Real.cos (1437/512) ≤ (-5902663/6250000)) ∧ ((410904831/1250000000) ≤ Real.sin (1437/512) ∧ Real.sin (1437/512) ≤ (3287238649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (671/640) ≤ t) (h4 : t ≤ (539/512)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (671/640) ≤ t ∧ t ≤ (539/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (380819/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (382573/524288) := imul_nn (380819/524288) (382573/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1491/2048) (877/524288) (by norm_num) hx2
  have hc2 : (74537437/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7476014979/10000000000) := cos_encl2 _ (1491/2048) (isub (74537437/100000000) (7476014979/10000000000) (imul_nn (7464874117/10000000000) (3732442281/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11130417/10000000000) (11130417/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6641487497/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3333235251/5000000000) := sin_encl2 _ (1491/2048) (iadd (6641487497/10000000000) (3333235251/5000000000) (imul_nn (831746793/1250000000) (1330796731/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12486847/10000000000) (12486847/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1048425461/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1057268427/2000000000) := imul_nn (1048425461/2000000000) (1057268427/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (934175479/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (471390761/1000000000) := imul_nn (934175479/2000000000) (471390761/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3048425461/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3057268427/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (934175479/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (471390761/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1207777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1212959/1048576) := imul_nn (1207777/1048576) (1212959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (591/512) (2591/1048576) (by norm_num) hx3
  have hc3 : (804601371/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4068213783/10000000000) := cos_encl2 _ (591/512) (isub (804601371/2000000000) (4068213783/10000000000) (imul_nn (4045604143/10000000000) (809123299/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2824661/1250000000) (2824661/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2283770691/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (228877597/250000000) := sin_encl2 _ (591/512) (iadd (2283770691/2500000000) (228877597/250000000) (imul_nn (4572539681/5000000000) (4572553641/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4998299/5000000000) (4998299/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1151416761/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2348785009/10000000000) := imul_nn (1151416761/5000000000) (2348785009/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1307266901/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (82589113/156250000) := imul_nn (1307266901/2500000000) (82589113/156250000) hp3 hs3 (by norm_num)
  have hS3 : (17544960827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2204390893/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9899944999/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4999805421/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1524045/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1530547/1048576) := imul_nn (1524045/1048576) (1530547/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2983/2048) (3251/1048576) (by norm_num) hx4
  have hc4 : (110924217/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (46834051/400000000) := cos_encl2 _ (2983/2048) (isub (110924217/1000000000) (46834051/400000000) (imul_nn (570021991/5000000000) (1140049463/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-7700453/2500000000) (7700453/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2482804867/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4969168213/5000000000) := sin_encl2 _ (2983/2048) (iadd (2482804867/2500000000) (4969168213/5000000000) (imul_nn (1241844259/1250000000) (4967400911/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-883651/2500000000) (883651/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (27432329/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (292712889/5000000000) := imul_nn (27432329/500000000) (292712889/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1228029763/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2484584699/5000000000) := imul_nn (1228029763/2500000000) (2484584699/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18093607407/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9110276461/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14812064051/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (187109753/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1769361/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1776751/1048576) := imul_nn (1769361/1048576) (1776751/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3463/2048) (3695/1048576) (by norm_num) hx5
  have hc5 : (-616657039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-36354311/312500000) := cos_encl2 _ (3463/2048) (isub (-616657039/5000000000) (-36354311/312500000) (imul_py (-149791217/1250000000) (-599161147/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17492171/5000000000) (17492171/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9923656317/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483040843/2500000000) := sin_encl2 _ (3463/2048) (iadd (9923656317/10000000000) (2483040843/2500000000) (imul_nn (620492439/625000000) (1985588133/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4222707/10000000000) (4222707/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-275777519/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-256879873/5000000000) := imul_px (-275777519/5000000000) (-256879873/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2191270017/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (555225027/1250000000) := imul_nn (2191270017/5000000000) (555225027/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (17542052369/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2213349147/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3838920817/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2426322557/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (984823/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (988937/524288) := imul_nn (984823/524288) (988937/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3855/2048) (2057/524288) (by norm_num) hx6
  have hc6 : (-1551239553/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-605552831/2000000000) := cos_encl2 _ (3855/2048) (isub (-1551239553/5000000000) (-605552831/2000000000) (imul_py (-3065133427/10000000000) (-1532554917/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37345679/10000000000) (37345679/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4753282281/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9530689413/10000000000) := sin_encl2 _ (3855/2048) (iadd (4753282281/5000000000) (9530689413/10000000000) (imul_nn (2379647589/2500000000) (9518663619/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6012897/5000000000) (6012897/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-19790347/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1218896789/10000000000) := imul_px (-19790347/156250000) (-1218896789/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3827088381/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1945444469/5000000000) := imul_nn (3827088381/10000000000) (1945444469/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16275470161/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16487896387/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11510846233/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11650734697/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (534817/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (537055/262144) := imul_nn (534817/262144) (537055/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4187/2048) (1119/262144) (by norm_num) hx7
  have hc7 : (-4599248873/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4523232657/10000000000) := cos_encl2 _ (4187/2048) (isub (-4599248873/10000000000) (-4523232657/10000000000) (imul_py (-570157693/1250000000) (-2280609993/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-37987329/10000000000) (37987329/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8879599769/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1114827709/1250000000) := sin_encl2 _ (4187/2048) (iadd (8879599769/10000000000) (1114827709/1250000000) (imul_nn (8899070181/10000000000) (444957563/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4867603/2500000000) (4867603/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-869176667/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1683826831/10000000000) := imul_px (-869176667/5000000000) (-1683826831/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (330553599/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1685461707/5000000000) := imul_nn (330553599/1000000000) (1685461707/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (14537116827/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3701017389/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3290903557/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3334049101/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1142969/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1147719/524288) := imul_nn (1142969/524288) (1147719/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2237/1024) (2375/524288) (by norm_num) hx8
  have hc8 : (-5796598599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1144495313/2000000000) := cos_encl2 _ (2237/1024) (isub (-5796598599/10000000000) (-1144495313/2000000000) (imul_py (-575956713/1000000000) (-2879754017/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-37031469/10000000000) (37031469/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8148627477/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2050223123/2500000000) := sin_encl2 _ (2237/1024) (iadd (8148627477/10000000000) (2050223123/2500000000) (imul_nn (4087359023/5000000000) (8174801923/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26090569/10000000000) (26090569/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1024703959/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-995298691/5000000000) := imul_px (-1024703959/5000000000) (-995298691/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2834548353/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2899454519/10000000000) := imul_nn (2834548353/10000000000) (2899454519/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12487708909/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6406736087/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29161776809/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29571847327/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1207777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1212959/524288) := imul_nn (1207777/524288) (1212959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (591/256) (2591/524288) (by norm_num) hx9
  have hc9 : (-6763165421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-668994731/1000000000) := cos_encl2 _ (591/256) (isub (-6763165421/10000000000) (-668994731/1000000000) (imul_py (-6726597437/10000000000) (-3363257647/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-2285499/625000000) (2285499/625000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (920773321/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (929095227/1250000000) := sin_encl2 _ (591/256) (iadd (920773321/1250000000) (929095227/1250000000) (imul_nn (1849857253/2500000000) (1849879843/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8310611/2500000000) (8310611/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2254389549/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-274003587/1250000000) := imul_px (-2254389549/10000000000) (-274003587/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2413605307/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1238794227/5000000000) := imul_nn (2413605307/10000000000) (1238794227/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (31979123/31250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5310721739/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7893845529/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32049435781/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (39549/16384) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (39715/16384) := imul_nn (39549/16384) (39715/16384) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2477/1024) (83/16384) (by norm_num) hx10
  have hc10 : (-3767039701/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7466973963/10000000000) := cos_encl2 _ (2477/1024) (isub (-3767039701/5000000000) (-7466973963/10000000000) (imul_py (-3750287403/5000000000) (-7500478559/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-8376149/2500000000) (8376149/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6575644289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5321379/8000000) := sin_encl2 _ (2477/1024) (iadd (6575644289/10000000000) (5321379/8000000) (imul_nn (3306820793/5000000000) (6613726453/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-37997297/10000000000) (37997297/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-476497241/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1159583161/5000000000) := imul_px (-476497241/2000000000) (-1159583161/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2042328373/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2103460719/10000000000) := imul_nn (2042328373/10000000000) (2103460719/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1570166631/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2075569289/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33617710489/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (68305793/20000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1317923/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1323485/524288) := imul_nn (1317923/524288) (1323485/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5159/2048) (2781/524288) (by norm_num) hx11
  have hc11 : (-2038718399/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8092899241/10000000000) := cos_encl2 _ (5159/2048) (isub (-2038718399/2500000000) (-8092899241/10000000000) (imul_py (-8123943563/10000000000) (-4061914637/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30930033/10000000000) (30930033/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5787909869/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1468544041/2500000000) := sin_encl2 _ (5159/2048) (iadd (5787909869/10000000000) (1468544041/2500000000) (imul_nn (2915501/5000000) (5831084033/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-43092131/10000000000) (43092131/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1229393949/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1197406617/5000000000) := imul_px (-1229393949/5000000000) (-1197406617/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (856365731/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (177113147/1000000000) := imul_nn (856365731/5000000000) (177113147/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (5392045257/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2953731961/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35330441951/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3592402797/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1365911/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1371753/524288) := imul_nn (1365911/524288) (1371753/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5347/2048) (2921/524288) (by norm_num) hx12
  have hc12 : (-4326231923/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1719185483/2000000000) := cos_encl2 _ (5347/2048) (isub (-4326231923/5000000000) (-1719185483/2000000000) (imul_py (-2156065639/2500000000) (-1724825741/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2820129/1000000000) (2820129/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5013699797/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2554938097/5000000000) := sin_encl2 _ (5347/2048) (iadd (5013699797/10000000000) (2554938097/5000000000) (imul_nn (1012349743/2000000000) (1265456819/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-24024459/5000000000) (24024459/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-624438167/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2433720781/10000000000) := imul_px (-624438167/2500000000) (-2433720781/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1419503073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (737547543/5000000000) := imul_nn (1419503073/10000000000) (737547543/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2894292589/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3473743141/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (574217891/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2337445191/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2819819/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2831637/1048576) := imul_nn (2819819/1048576) (2831637/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5519/2048) (5909/1048576) (by norm_num) hx13
  have hc13 : (-9042827517/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8993989639/10000000000) := cos_encl2 _ (5519/2048) (isub (-9042827517/10000000000) (-8993989639/10000000000) (imul_py (-9018480177/10000000000) (-9018336979/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1217367/500000000) (1217367/500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (266852753/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4371355641/10000000000) := sin_encl2 _ (5519/2048) (iadd (266852753/625000000) (4371355641/10000000000) (imul_nn (4320465543/10000000000) (2160267073/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10164299/2000000000) (10164299/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-501606089/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2444994013/10000000000) := imul_px (-501606089/2000000000) (-2444994013/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1160692257/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1212396567/10000000000) := imul_nn (1160692257/10000000000) (1212396567/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (3017673/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (128593641/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37910637281/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38611519623/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1450545/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1456591/524288) := imul_nn (1450545/524288) (1456591/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2839/1024) (3023/524288) (by norm_num) hx14
  have hc14 : (-1168401693/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9305451003/10000000000) := cos_encl2 _ (2839/1024) (isub (-1168401693/1250000000) (-9305451003/10000000000) (imul_py (-932640979/1000000000) (-9326254757/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10401877/5000000000) (10401877/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1777111223/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (915458249/2500000000) := sin_encl2 _ (2839/1024) (iadd (1777111223/5000000000) (915458249/2500000000) (imul_nn (901999433/2500000000) (360805771/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-26887643/5000000000) (26887643/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2498149247/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1218117051/5000000000) := imul_px (-2498149247/10000000000) (-1218117051/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (465260519/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (489333281/5000000000) := imul_nn (465260519/5000000000) (489333281/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2111887103/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-703742487/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38841158319/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7918037237/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (2977139/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2989709/1048576) := imul_nn (2977139/1048576) (2989709/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5827/2048) (6285/1048576) (by norm_num) hx15
  have hc15 : (-1197688999/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-954632921/1000000000) := cos_encl2 _ (5827/2048) (isub (-1197688999/1250000000) (-954632921/1000000000) (imul_py (-9564006501/10000000000) (-9563834701/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-17505491/10000000000) (17505491/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2863201033/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2977903807/10000000000) := sin_encl2 _ (5827/2048) (iadd (2863201033/10000000000) (2977903807/10000000000) (imul_nn (730131547/2500000000) (730144663/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-11465031/2000000000) (11465031/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2473937161/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1206624943/5000000000) := imul_px (-2473937161/10000000000) (-1206624943/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (90474823/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (768891893/10000000000) := imul_nn (90474823/1250000000) (768891893/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-573228033/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-191036743/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (39564956903/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (20179539039/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1524045/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1530547/524288) := imul_nn (1524045/524288) (1530547/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (2983/1024) (3251/524288) (by norm_num) hx16
  have hc16 : (-9754103681/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2431455989/2500000000) := cos_encl2 _ (2983/1024) (isub (-9754103681/10000000000) (-2431455989/2500000000) (imul_py (-1948011489/2000000000) (-608741887/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3511559/2500000000) (3511559/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (2204793491/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2325629151/10000000000) := sin_encl2 _ (2983/1024) (iadd (2204793491/10000000000) (2325629151/10000000000) (imul_nn (1132594773/5000000000) (283154137/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-12079211/2000000000) (12079211/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-609631771/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2379353327/10000000000) := imul_px (-609631771/2500000000) (-2379353327/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (539386971/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (116281513/2000000000) := imul_nn (539386971/10000000000) (116281513/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1756087837/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6200088187/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (20052171937/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (40940485643/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3114739/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3127565/1048576) := imul_nn (3114739/1048576) (3127565/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (381/128) (6413/1048576) (by norm_num) hx17
  have hc17 : (-2468545343/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-985390219/1000000000) := cos_encl2 _ (381/128) (isub (-2468545343/2500000000) (-985390219/1000000000) (imul_py (-4932067011/5000000000) (-493197477/500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-200947/200000000) (200947/200000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (791230917/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (85157447/500000000) := sin_encl2 _ (381/128) (iadd (791230917/5000000000) (85157447/500000000) (imul_nn (205348753/1250000000) (6571283/40000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6032819/1000000000) (6032819/1000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1197421091/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-29220031/125000000) := imul_px (-1197421091/5000000000) (-29220031/125000000) hp17 hc17 (by norm_num)
  have hi17 : (938503/25000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (20653727/500000000) := imul_nn (938503/25000000) (20653727/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-941919353/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8537690667/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (20239872537/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (41353560183/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (33617157/80000000) (941919353/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (21220241363/5000000000) (21767157167/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-20356158547/5000000000) (-496740527/125000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5930310257/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (8504668939/10000000000) := iadd (5930310257/10000000000) (8504668939/10000000000) (iadd (46642627351/10000000000) (48243911099/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4957954407/5000000000) (-4475617529/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-5169195023/2500000000) (-1245226533/625000000) hM hI17 (by norm_num)
  have f3 := icmul (15954551/25000000) (351113359/500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1492724267/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2671862317/5000000000) := isub (1492724267/5000000000) (2671862317/5000000000) (isub (5003857857/5000000000) (5862772517/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5930310257/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1492724267/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (65/128) (539/512) (4069075/16777216) (5930310257/10000000000) (1492724267/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (539/512) ≤ t) (h4 : t ≤ (1353/1280)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (539/512) ≤ t ∧ t ≤ (1353/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (764659/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (768269/1048576) := imul_nn (764659/1048576) (768269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (1805/1048576) (by norm_num) hx2
  have hc2 : (929231973/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1864212527/2500000000) := cos_encl2 _ (1497/2048) (isub (929231973/1250000000) (1864212527/2500000000) (imul_nn (744534743/1000000000) (3722679231/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-5745823/5000000000) (5745823/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6662998647/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1337728231/2000000000) := sin_encl2 _ (1497/2048) (iadd (6662998647/10000000000) (1337728231/2000000000) (imul_nn (1335162991/2000000000) (6675824847/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-3204077/2500000000) (3204077/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (653517547/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5272790521/10000000000) := imul_nn (653517547/1250000000) (5272790521/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (187440237/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4729584633/10000000000) := imul_nn (187440237/400000000) (4729584633/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1903517547/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15272790521/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (187440237/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4729584633/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (606137/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (608839/524288) := imul_nn (606137/524288) (608839/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (1351/524288) (by norm_num) hx3
  have hc3 : (3981764847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2014500027/5000000000) := cos_encl2 _ (2373/2048) (isub (3981764847/10000000000) (2014500027/5000000000) (imul_nn (4005375801/10000000000) (40053891/100000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-11805477/5000000000) (11805477/5000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9152445887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9173118707/10000000000) := sin_encl2 _ (2373/2048) (iadd (9152445887/10000000000) (9173118707/10000000000) (imul_nn (4581383543/5000000000) (2290699377/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_px (-10321199/10000000000) (10321199/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (142451621/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (465228989/2000000000) := imul_nn (142451621/625000000) (465228989/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5239006533/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5296104101/10000000000) := imul_nn (5239006533/10000000000) (5296104101/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2188420789/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8799467733/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4962506229/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5012844367/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1530291/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1536589/1048576) := imul_nn (1530291/1048576) (1536589/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2995/2048) (3149/1048576) (by norm_num) hx4
  have hc4 : (525979331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277918363/2500000000) := cos_encl2 _ (2995/2048) (isub (525979331/5000000000) (277918363/2500000000) (imul_nn (1081813617/10000000000) (1081818497/10000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-5970991/2000000000) (5970991/2000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2484504389/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9944560051/10000000000) := sin_encl2 _ (2995/2048) (iadd (2484504389/2500000000) (9944560051/10000000000) (imul_nn (2485316597/2500000000) (9941311219/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50763/156250000) (50763/156250000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (520313361/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (555836859/10000000000) := imul_nn (520313361/10000000000) (555836859/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4915481481/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4972281211/10000000000) := imul_nn (4915481481/10000000000) (4972281211/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18027679673/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (726190893/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14840493939/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2999593989/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1776583/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1783865/1048576) := imul_nn (1776583/1048576) (1783865/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3477/2048) (3641/1048576) (by norm_num) hx5
  have hc5 : (-130061181/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1231716537/10000000000) := cos_encl2 _ (3477/2048) (isub (-130061181/1000000000) (-1231716537/10000000000) (imul_py (-1266167991/10000000000) (-316540089/2500000000) pt51.1 hd5.1 (by norm_num)) (imul_px (-34443819/10000000000) (34443819/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9915060703/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9923913607/10000000000) := sin_encl2 _ (3477/2048) (iadd (9915060703/10000000000) (9923913607/10000000000) (imul_nn (4959728627/5000000000) (77496227/78125000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-4396551/10000000000) (4396551/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-58165151/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-21758299/400000000) := imul_px (-58165151/1000000000) (-21758299/400000000) hp5 hc5 (by norm_num)
  have hi5 : (547342999/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (554763851/1250000000) := imul_nn (547342999/1250000000) (554763851/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (17446028163/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (352216297/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19219237931/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19436080753/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1977873/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1986031/1048576) := imul_nn (1977873/1048576) (1986031/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3871/2048) (4079/1048576) (by norm_num) hx6
  have hc6 : (-397042171/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3102446257/10000000000) := cos_encl2 _ (3871/2048) (isub (-397042171/1250000000) (-3102446257/10000000000) (imul_py (-313940369/1000000000) (-627875987/2000000000) pt52.1 hd6.1 (by norm_num)) (imul_px (-18466839/5000000000) (18466839/5000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4741071393/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4753319711/5000000000) := sin_encl2 _ (3871/2048) (iadd (4741071393/5000000000) (4753319711/5000000000) (imul_nn (1898871037/2000000000) (9494427023/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_nx (-12212399/10000000000) (12212399/10000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1296734727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-312240451/2500000000) := imul_px (-1296734727/10000000000) (-312240451/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (954314207/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3881070567/10000000000) := imul_nn (954314207/2500000000) (3881070567/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4037323359/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8180926523/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23036494759/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (582928783/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2148035/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2156861/1048576) := imul_nn (2148035/1048576) (2156861/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1051/512) (4413/1048576) (by norm_num) hx7
  have hc7 : (-1168066371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4597640391/10000000000) := cos_encl2 _ (1051/512) (isub (-1168066371/2500000000) (-4597640391/10000000000) (imul_py (-2317486731/5000000000) (-4634932413/10000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-18646011/5000000000) (18646011/5000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8841398013/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8880489659/10000000000) := sin_encl2 _ (1051/512) (iadd (8841398013/10000000000) (8880489659/10000000000) (imul_nn (8860904599/10000000000) (8860983073/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-9753293/5000000000) (9753293/5000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1765951029/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1711525989/10000000000) := imul_px (-1765951029/10000000000) (-1711525989/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (658262987/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3356510863/10000000000) := imul_nn (658262987/2000000000) (3356510863/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14383342407/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14650327057/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13163904847/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26673662183/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2295001/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2304807/1048576) := imul_nn (2295001/1048576) (2304807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (4903/1048576) (by norm_num) hx8
  have hc8 : (-733647337/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5793142747/10000000000) := cos_encl2 _ (1123/512) (isub (-733647337/1250000000) (-5793142747/10000000000) (imul_py (-1166238519/2000000000) (-364445553/625000000) pt54.1 hd8.1 (by norm_num)) (imul_px (-37986101/10000000000) (37986101/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4048255479/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (815113151/1000000000) := sin_encl2 _ (1123/512) (iadd (4048255479/5000000000) (815113151/1000000000) (imul_nn (8123776829/10000000000) (8123865639/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-27265871/10000000000) (27265871/10000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-518767217/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-251897379/1250000000) := imul_px (-518767217/2500000000) (-251897379/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2816419313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (720465337/2500000000) := imul_nn (2816419313/10000000000) (720465337/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (12308273539/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (505405921/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29144229007/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29555523531/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1212727/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1217737/524288) := imul_nn (1212727/524288) (1217737/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4747/2048) (2505/524288) (by norm_num) hx9
  have hc9 : (-3415004703/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6759822759/10000000000) := cos_encl2 _ (4747/2048) (isub (-3415004703/5000000000) (-6759822759/10000000000) (imul_py (-6794954863/10000000000) (-3397438651/5000000000) pt55.1 hd9.1 (by norm_num)) (imul_px (-35054543/10000000000) (35054543/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7304247461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (147385251/200000000) := sin_encl2 _ (4747/2048) (iadd (7304247461/10000000000) (147385251/200000000) (imul_nn (7336713133/10000000000) (3668398439/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_nx (-4058209/1250000000) (4058209/1250000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-284583861/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2214924091/10000000000) := imul_px (-284583861/1250000000) (-2214924091/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1196655167/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1228211011/5000000000) := imul_nn (1196655167/5000000000) (1228211011/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (10031602651/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5210111967/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31537539341/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32011945553/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2541759/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2552641/1048576) := imul_nn (2541759/1048576) (2552641/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4975/2048) (5441/1048576) (by norm_num) hx10
  have hc10 : (-7601913201/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7533976587/10000000000) := cos_encl2 _ (4975/2048) (isub (-7601913201/10000000000) (-7533976587/10000000000) (imul_py (-7567995837/10000000000) (-7567893951/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-8479341/2500000000) (8479341/2500000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6497112029/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1643934953/2500000000) := sin_encl2 _ (4975/2048) (iadd (6497112029/10000000000) (1643934953/2500000000) (imul_nn (6536381921/10000000000) (40852937/62500000) pt56.2 hd10.1 (by norm_num)) (imul_nx (-9817473/2500000000) (9817473/2500000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1201968573/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2339976657/10000000000) := imul_px (-1201968573/5000000000) (-2339976657/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (40358741/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2079432477/10000000000) := imul_nn (40358741/200000000) (2079432477/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1525533101/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8080247277/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33555476391/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3409137803/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1323273/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1328887/524288) := imul_nn (1323273/524288) (1328887/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1295/512) (2807/524288) (by norm_num) hx11
  have hc11 : (-8214078397/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-203810449/250000000) := cos_encl2 _ (1295/512) (isub (-8214078397/10000000000) (-203810449/250000000) (imul_py (-4091653411/5000000000) (-1636637907/2000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-1230863/400000000) (1230863/400000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5703581583/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (46330317/80000000) := sin_encl2 _ (1295/512) (iadd (5703581583/10000000000) (46330317/80000000) (imul_nn (359212151/625000000) (718434599/1250000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-43812833/10000000000) (43812833/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-309579853/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1206212869/5000000000) := imul_px (-309579853/1250000000) (-1206212869/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1687777427/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (436535057/2500000000) := imul_nn (1687777427/10000000000) (436535057/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (5151026681/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5667821539/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17621626909/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17918759129/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2742617/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2754215/1048576) := imul_nn (2742617/1048576) (2754215/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (671/256) (5799/1048576) (by norm_num) hx12
  have hc12 : (-8703214953/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8648075903/10000000000) := cos_encl2 _ (671/256) (isub (-8703214953/10000000000) (-8648075903/10000000000) (imul_py (-1735142353/2000000000) (-8675579091/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-6875797/2500000000) (6875797/2500000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4925074501/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (313819383/625000000) := sin_encl2 _ (671/256) (iadd (4925074501/10000000000) (313819383/625000000) (imul_nn (310815893/625000000) (4973130341/10000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-47979787/10000000000) (47979787/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-125620163/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1224242657/5000000000) := imul_px (-125620163/500000000) (-1224242657/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (174301381/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (724735257/5000000000) := imul_nn (174301381/1250000000) (724735257/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (2638623421/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (128773449/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18318832433/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9321747193/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2831051/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2842933/1048576) := imul_nn (2831051/1048576) (2842933/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5541/2048) (5941/1048576) (by norm_num) hx13
  have hc13 : (-2272074959/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9040296547/10000000000) := cos_encl2 _ (5541/2048) (isub (-2272074959/2500000000) (-9040296547/10000000000) (imul_py (-1133046367/1250000000) (-9064225447/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_px (-239289/100000000) (239289/100000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (417198401/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4274765247/10000000000) := sin_encl2 _ (5541/2048) (iadd (417198401/1000000000) (4274765247/10000000000) (imul_nn (2111670367/5000000000) (4223408523/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-12839181/2500000000) (12839181/2500000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-630160551/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-76799451/312500000) := imul_px (-630160551/2500000000) (-76799451/312500000) hp13 hc13 (by norm_num)
  have hi13 : (226828723/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1185607197/10000000000) := imul_nn (226828723/2000000000) (1185607197/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (117981217/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (761753793/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37771808481/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38472595969/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2912751/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2925073/1048576) := imul_nn (2912751/1048576) (2925073/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5701/2048) (6161/1048576) (by norm_num) hx14
  have hc14 : (-9386923711/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9345596583/10000000000) := cos_encl2 _ (5701/2048) (isub (-9386923711/10000000000) (-9345596583/10000000000) (imul_py (-1873268197/2000000000) (-9366179309/10000000000) pt60.1 hd14.1 (by norm_num)) (imul_px (-10291363/5000000000) (10291363/5000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (689599841/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1779062593/5000000000) := sin_encl2 _ (5701/2048) (iadd (689599841/2000000000) (1779062593/5000000000) (imul_nn (3503031961/10000000000) (350309243/1000000000) pt60.2 hd14.1 (by norm_num)) (imul_nx (-13758189/2500000000) (13758189/2500000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2508762241/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-305843063/1250000000) := imul_px (-2508762241/10000000000) (-305843063/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (225677757/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (950949469/10000000000) := imul_nn (225677757/2500000000) (950949469/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-74711907/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1684990711/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38674519509/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19711772719/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (2988857/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3001543/1048576) := imul_nn (2988857/1048576) (3001543/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2925/1024) (6343/1048576) (by norm_num) hx15
  have hc15 : (-9613218369/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-478950519/500000000) := cos_encl2 _ (2925/1024) (isub (-9613218369/10000000000) (-478950519/500000000) (imul_py (-4798101081/5000000000) (-9596026587/10000000000) pt61.1 hd15.1 (by norm_num)) (imul_px (-17016207/10000000000) (17016207/10000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (550977613/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (574207477/2000000000) := sin_encl2 _ (2925/1024) (iadd (550977613/2000000000) (574207477/2000000000) (imul_nn (2812936991/10000000000) (2812988459/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_nx (-29024463/5000000000) (29024463/5000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2482123717/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2421511473/10000000000) := imul_px (-2482123717/10000000000) (-2421511473/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (69641777/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (370649543/5000000000) := imul_nn (69641777/1000000000) (370649543/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4872904741/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-513312773/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (39370937279/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (10041211131/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3060583/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3073177/1048576) := imul_nn (3060583/1048576) (3073177/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (2995/1024) (6297/1048576) (by norm_num) hx16
  have hc16 : (-1955770151/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1950568129/2000000000) := cos_encl2 _ (2995/1024) (isub (-1955770151/2000000000) (-1950568129/2000000000) (imul_py (-9765933749/10000000000) (-9765757651/10000000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-6458503/5000000000) (6458503/5000000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (2092252847/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (552396527/2500000000) := sin_encl2 _ (2995/1024) (iadd (2092252847/10000000000) (552396527/2500000000) (imul_nn (537725021/2500000000) (2150938871/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_nx (-58647237/10000000000) (58647237/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-488942771/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2385962767/10000000000) := imul_px (-488942771/2000000000) (-2385962767/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (511854707/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (552396791/10000000000) := imul_nn (511854707/10000000000) (552396791/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1829404649/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6492464951/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19941395993/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8143448263/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (195469/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (196275/65536) := imul_nn (195469/65536) (196275/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6121/2048) (403/65536) (by norm_num) hx17
  have hc17 : (-1978562713/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2468476173/2500000000) := cos_encl2 _ (6121/2048) (isub (-1978562713/2000000000) (-2468476173/2500000000) (imul_py (-4941726281/5000000000) (-1976653139/2000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-9361003/10000000000) (9361003/10000000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (1461484531/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (791532893/5000000000) := sin_encl2 _ (6121/2048) (iadd (1461484531/10000000000) (791532893/5000000000) (imul_nn (1522260767/10000000000) (30445791/200000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-15194059/2500000000) (15194059/2500000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-479872231/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-468469519/2000000000) := imul_px (-479872231/2000000000) (-468469519/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (34670223/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (299961/7812500) := imul_nn (34670223/1000000000) (299961/7812500) hp17 hs17 (by norm_num)
  have hS17 : (-9716979751/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-4417406273/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5028686777/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8220238279/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18 : (398779/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (400453/131072) := imul_nn (398779/131072) (400453/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1561/512) (837/131072) (by norm_num) hx18
  have hc18 : (-4981459913/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9950886271/10000000000) := cos_encl2 _ (1561/512) (isub (-4981459913/5000000000) (-9950886271/10000000000) (imul_py (-9957004557/10000000000) (-497840077/500000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-5915269/10000000000) (5915269/10000000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (862713061/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (989898893/10000000000) := sin_encl2 _ (1561/512) (iadd (862713061/10000000000) (989898893/10000000000) (imul_nn (926296533/10000000000) (926315421/10000000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-3973967/625000000) (3973967/625000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2348284069/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-286634489/1250000000) := imul_px (-2348284069/10000000000) (-286634489/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (198803049/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (233321541/10000000000) := imul_nn (198803049/10000000000) (233321541/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-603263191/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-5563944229/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (8085659453/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5166814117/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (13692519/25000000) (603263191/1000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (42560258253/10000000000) (43691871877/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-21134556621/5000000000) (-2579710401/625000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5768152611/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (8449137371/10000000000) := iadd (5768152611/10000000000) (8449137371/10000000000) (iadd (48037265853/10000000000) (49724503787/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6376680449/5000000000) (-117147107/100000000) hT hS18 (by norm_num)
  have f2 := imul_py (-5166814117/2500000000) (-124364391/62500000) hM hI18 (by norm_num)
  have f3 := icmul (1789227441/5000000000) (2099893869/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (736288481/2500000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2687045443/5000000000) := isub (736288481/2500000000) (2687045443/5000000000) (isub (3572470831/5000000000) (1119068221/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5768152611/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (736288481/2500000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (1/2) (65/128) (1353/1280) (1977215/8388608) (5768152611/10000000000) (736288481/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (671/640) ≤ t) (h4 : t ≤ (539/512)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (671/640) ≤ t ∧ t ≤ (539/512) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (380819/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (382573/524288) := imul_nn (380819/524288) (382573/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1491/2048) (877/524288) (by norm_num) hx2
  have hc2 : (74537437/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7476014979/10000000000) := cos_encl2 _ (1491/2048) (isub (74537437/100000000) (7476014979/10000000000) (imul_nn (7464874117/10000000000) (3732442281/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11130417/10000000000) (11130417/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6641487497/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3333235251/5000000000) := sin_encl2 _ (1491/2048) (iadd (6641487497/10000000000) (3333235251/5000000000) (imul_nn (831746793/1250000000) (1330796731/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12486847/10000000000) (12486847/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5213817039/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2628896327/5000000000) := imul_nn (5213817039/10000000000) (2628896327/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4645652181/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2344224813/5000000000) := imul_nn (4645652181/10000000000) (2344224813/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15213817039/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7628896327/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4645652181/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2344224813/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (1207777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1212959/1048576) := imul_nn (1207777/1048576) (1212959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (591/512) (2591/1048576) (by norm_num) hx3
  have hc3 : (804601371/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4068213783/10000000000) := cos_encl2 _ (591/512) (isub (804601371/2000000000) (4068213783/10000000000) (imul_nn (4045604143/10000000000) (809123299/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2824661/1250000000) (2824661/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2283770691/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (228877597/250000000) := sin_encl2 _ (591/512) (iadd (2283770691/2500000000) (228877597/250000000) (imul_nn (4572539681/5000000000) (4572553641/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4998299/5000000000) (4998299/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1141576503/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (72772247/312500000) := imul_nn (1141576503/5000000000) (72772247/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1036875771/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (262026537/500000000) := imul_nn (1036875771/2000000000) (262026537/500000000) hp3 hs3 (by norm_num)
  have hS3 : (3499394009/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8793252279/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2457507759/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4964490183/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (1524045/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1530547/1048576) := imul_nn (1524045/1048576) (1530547/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2983/2048) (3251/1048576) (by norm_num) hx4
  have hc4 : (110924217/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (46834051/400000000) := cos_encl2 _ (2983/2048) (isub (110924217/1000000000) (46834051/400000000) (imul_nn (570021991/5000000000) (1140049463/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-7700453/2500000000) (7700453/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2482804867/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4969168213/5000000000) := sin_encl2 _ (2983/2048) (iadd (2482804867/2500000000) (4969168213/5000000000) (imul_nn (1241844259/1250000000) (4967400911/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-883651/2500000000) (883651/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (271368269/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (18097489/312500000) := imul_nn (271368269/5000000000) (18097489/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4859205519/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4915642161/10000000000) := imul_nn (4859205519/10000000000) (4915642161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18039706583/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9082812103/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2937847311/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14844622527/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (1769361/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1776751/1048576) := imul_nn (1769361/1048576) (1776751/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3463/2048) (3695/1048576) (by norm_num) hx5
  have hc5 : (-616657039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-36354311/312500000) := cos_encl2 _ (3463/2048) (isub (-616657039/5000000000) (-36354311/312500000) (imul_py (-149791217/1250000000) (-599161147/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17492171/5000000000) (17492171/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9923656317/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483040843/2500000000) := sin_encl2 _ (3463/2048) (iadd (9923656317/10000000000) (2483040843/2500000000) (imul_nn (620492439/625000000) (1985588133/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4222707/10000000000) (4222707/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-272331679/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-253670143/5000000000) := imul_px (-272331679/5000000000) (-253670143/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (173111197/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (548287491/1250000000) := imul_nn (173111197/400000000) (548287491/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (699801729/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (220728549/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (118856353/62500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3846184491/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (984823/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (988937/524288) := imul_nn (984823/524288) (988937/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3855/2048) (2057/524288) (by norm_num) hx6
  have hc6 : (-1551239553/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-605552831/2000000000) := cos_encl2 _ (3855/2048) (isub (-1551239553/5000000000) (-605552831/2000000000) (imul_py (-3065133427/10000000000) (-1532554917/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37345679/10000000000) (37345679/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4753282281/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9530689413/10000000000) := sin_encl2 _ (3855/2048) (iadd (4753282281/5000000000) (9530689413/10000000000) (imul_nn (2379647589/2500000000) (9518663619/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6012897/5000000000) (6012897/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1248975953/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-48078139/400000000) := imul_px (-1248975953/10000000000) (-48078139/400000000) hp6 hc6 (by norm_num)
  have hi6 : (471736227/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1918401621/5000000000) := imul_nn (471736227/1250000000) (1918401621/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2030758409/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3291266089/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2848863287/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23067725697/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (534817/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (537055/262144) := imul_nn (534817/262144) (537055/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4187/2048) (1119/262144) (by norm_num) hx7
  have hc7 : (-4599248873/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4523232657/10000000000) := cos_encl2 _ (4187/2048) (isub (-4599248873/10000000000) (-4523232657/10000000000) (imul_py (-570157693/1250000000) (-2280609993/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-37987329/10000000000) (37987329/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8879599769/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1114827709/1250000000) := sin_encl2 _ (4187/2048) (iadd (8879599769/10000000000) (1114827709/1250000000) (imul_nn (8899070181/10000000000) (444957563/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4867603/2500000000) (4867603/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-856063069/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-829211079/5000000000) := imul_px (-856063069/5000000000) (-829211079/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1627831921/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1660032507/5000000000) := imul_nn (1627831921/5000000000) (1660032507/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7266970567/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14797908287/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13023285069/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26387790711/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (1142969/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1147719/524288) := imul_nn (1142969/524288) (1147719/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2237/1024) (2375/524288) (by norm_num) hx8
  have hc8 : (-5796598599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1144495313/2000000000) := cos_encl2 _ (2237/1024) (isub (-5796598599/10000000000) (-1144495313/2000000000) (imul_py (-575956713/1000000000) (-2879754017/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-37031469/10000000000) (37031469/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8148627477/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2050223123/2500000000) := sin_encl2 _ (2237/1024) (iadd (8148627477/10000000000) (2050223123/2500000000) (imul_nn (4087359023/5000000000) (8174801923/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26090569/10000000000) (26090569/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2016382899/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1958520273/10000000000) := imul_px (-2016382899/10000000000) (-1958520273/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1394435777/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2852731493/10000000000) := imul_nn (1394435777/5000000000) (2852731493/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2503511647/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6419694007/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7208860423/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7310130551/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (1207777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1212959/524288) := imul_nn (1207777/524288) (1212959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (591/256) (2591/524288) (by norm_num) hx9
  have hc9 : (-6763165421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-668994731/1000000000) := cos_encl2 _ (591/256) (isub (-6763165421/10000000000) (-668994731/1000000000) (imul_py (-6726597437/10000000000) (-3363257647/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-2285499/625000000) (2285499/625000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (920773321/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (929095227/1250000000) := sin_encl2 _ (591/256) (iadd (920773321/1250000000) (929095227/1250000000) (imul_nn (1849857253/2500000000) (1849879843/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8310611/2500000000) (8310611/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-554005341/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2154721863/10000000000) := imul_px (-554005341/2500000000) (-2154721863/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2372527393/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (97416863/400000000) := imul_nn (2372527393/10000000000) (97416863/400000000) hp9 hs9 (by norm_num)
  have hS9 : (10301536871/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10684666151/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6241593817/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31675943779/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (39549/16384) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (39715/16384) := imul_nn (39549/16384) (39715/16384) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2477/1024) (83/16384) (by norm_num) hx10
  have hc10 : (-3767039701/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7466973963/10000000000) := cos_encl2 _ (2477/1024) (isub (-3767039701/5000000000) (-7466973963/10000000000) (imul_py (-3750287403/5000000000) (-7500478559/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-8376149/2500000000) (8376149/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6575644289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5321379/8000000) := sin_encl2 _ (2477/1024) (iadd (6575644289/10000000000) (5321379/8000000) (imul_nn (3306820793/5000000000) (6613726453/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-37997297/10000000000) (37997297/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2340010837/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-455564021/2000000000) := imul_px (-2340010837/10000000000) (-455564021/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (2005917637/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (258244983/1250000000) := imul_nn (2005917637/10000000000) (258244983/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (3980763017/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4203423023/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16606943361/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33741903643/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (1317923/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1323485/524288) := imul_nn (1317923/524288) (1323485/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5159/2048) (2781/524288) (by norm_num) hx11
  have hc11 : (-2038718399/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8092899241/10000000000) := cos_encl2 _ (5159/2048) (isub (-2038718399/2500000000) (-8092899241/10000000000) (imul_py (-8123943563/10000000000) (-4061914637/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-30930033/10000000000) (30930033/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5787909869/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1468544041/2500000000) := sin_encl2 _ (5159/2048) (iadd (5787909869/10000000000) (1468544041/2500000000) (imul_nn (2915501/5000000) (5831084033/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-43092131/10000000000) (43092131/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2413154829/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2350367741/10000000000) := imul_px (-2413154829/10000000000) (-2350367741/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (13132381/78125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (6790081/39062500) := imul_nn (13132381/78125000) (6790081/39062500) hp11 hs11 (by norm_num)
  have hS11 : (1109674241/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1211295661/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3489483149/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35480164379/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (1365911/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1371753/524288) := imul_nn (1365911/524288) (1371753/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5347/2048) (2921/524288) (by norm_num) hx12
  have hc12 : (-4326231923/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1719185483/2000000000) := cos_encl2 _ (5347/2048) (isub (-4326231923/5000000000) (-1719185483/2000000000) (imul_py (-2156065639/2500000000) (-1724825741/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2820129/1000000000) (2820129/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5013699797/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2554938097/5000000000) := sin_encl2 _ (5347/2048) (iadd (5013699797/10000000000) (2554938097/5000000000) (imul_nn (1012349743/2000000000) (1265456819/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-24024459/5000000000) (24024459/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-244973023/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2386929759/10000000000) := imul_px (-244973023/1000000000) (-2386929759/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1392211529/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (723367263/5000000000) := imul_nn (1392211529/10000000000) (723367263/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (123945639/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1834774273/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36287043019/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7385379781/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-72244237/400000000) (-750452111/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (7608939333/2000000000) (242963849/62500000) hT hI12 (by norm_num)
  have e3 := icmul (-734919069/250000000) (-7160789277/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (342091399/500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (873015451/1000000000) := iadd (342091399/500000000) (873015451/1000000000) (iadd (1811929537/500000000) (18686655809/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3248731397/10000000000) (482882487/1250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3634991611/2000000000) (-8788268231/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (4176634587/2500000000) (2170101789/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3464453547/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5331479603/10000000000) := isub (3464453547/10000000000) (5331479603/10000000000) (isub (20825267859/10000000000) (22038017951/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (342091399/500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3464453547/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (65/128) (33/64) (539/512) (1187513/4194304) (342091399/500000000) (3464453547/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (539/512) ≤ t) (h4 : t ≤ (1353/1280)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (539/512) ≤ t ∧ t ≤ (1353/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (764659/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (768269/1048576) := imul_nn (764659/1048576) (768269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (1805/1048576) (by norm_num) hx2
  have hc2 : (929231973/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1864212527/2500000000) := cos_encl2 _ (1497/2048) (isub (929231973/1250000000) (1864212527/2500000000) (imul_nn (744534743/1000000000) (3722679231/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-5745823/5000000000) (5745823/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6662998647/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1337728231/2000000000) := sin_encl2 _ (1497/2048) (iadd (6662998647/10000000000) (1337728231/2000000000) (imul_nn (1335162991/2000000000) (6675824847/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-3204077/2500000000) (3204077/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2599952823/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1311078557/2500000000) := imul_nn (2599952823/5000000000) (1311078557/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4660699009/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4593791/9765625) := imul_nn (4660699009/10000000000) (4593791/9765625) hp2 hs2 (by norm_num)
  have hS2 : (7599952823/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3811078557/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4660699009/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4593791/9765625) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (606137/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (608839/524288) := imul_nn (606137/524288) (608839/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (1351/524288) (by norm_num) hx3
  have hc3 : (3981764847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2014500027/5000000000) := cos_encl2 _ (2373/2048) (isub (3981764847/10000000000) (2014500027/5000000000) (imul_nn (4005375801/10000000000) (40053891/100000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-11805477/5000000000) (11805477/5000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9152445887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9173118707/10000000000) := sin_encl2 _ (2373/2048) (iadd (9152445887/10000000000) (9173118707/10000000000) (imul_nn (4581383543/5000000000) (2290699377/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_px (-10321199/10000000000) (10321199/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (282468397/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1153132663/5000000000) := imul_nn (282468397/1250000000) (1153132663/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1038846569/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5250842721/10000000000) := imul_nn (1038846569/2000000000) (5250842721/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8729826411/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8775289777/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4927465927/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1990976941/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (1530291/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1536589/1048576) := imul_nn (1530291/1048576) (1536589/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2995/2048) (3149/1048576) (by norm_num) hx4
  have hc4 : (525979331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277918363/2500000000) := cos_encl2 _ (2995/2048) (isub (525979331/5000000000) (277918363/2500000000) (imul_nn (1081813617/10000000000) (1081818497/10000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-5970991/2000000000) (5970991/2000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2484504389/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9944560051/10000000000) := sin_encl2 _ (2995/2048) (iadd (2484504389/2500000000) (9944560051/10000000000) (imul_nn (2485316597/2500000000) (9941311219/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50763/156250000) (50763/156250000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (257354263/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (274924729/5000000000) := imul_nn (257354263/5000000000) (274924729/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4862531727/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2459360227/5000000000) := imul_nn (4862531727/10000000000) (2459360227/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4493590337/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4525107253/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14717463581/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14873605159/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (1776583/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1783865/1048576) := imul_nn (1776583/1048576) (1783865/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3477/2048) (3641/1048576) (by norm_num) hx5
  have hc5 : (-130061181/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1231716537/10000000000) := cos_encl2 _ (3477/2048) (isub (-130061181/1000000000) (-1231716537/10000000000) (imul_py (-1266167991/10000000000) (-316540089/2500000000) pt51.1 hd5.1 (by norm_num)) (imul_px (-34443819/10000000000) (34443819/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9915060703/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9923913607/10000000000) := sin_encl2 _ (3477/2048) (iadd (9915060703/10000000000) (9923913607/10000000000) (imul_nn (4959728627/5000000000) (77496227/78125000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-4396551/10000000000) (4396551/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-22975351/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-134290173/2500000000) := imul_px (-22975351/400000000) (-134290173/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (864806263/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4382656619/10000000000) := imul_nn (864806263/2000000000) (4382656619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17399977573/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (109770427/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1190093431/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9628130889/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (1977873/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1986031/1048576) := imul_nn (1977873/1048576) (1986031/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3871/2048) (4079/1048576) (by norm_num) hx6
  have hc6 : (-397042171/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3102446257/10000000000) := cos_encl2 _ (3871/2048) (isub (-397042171/1250000000) (-3102446257/10000000000) (imul_py (-313940369/1000000000) (-627875987/2000000000) pt52.1 hd6.1 (by norm_num)) (imul_px (-18466839/5000000000) (18466839/5000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4741071393/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4753319711/5000000000) := sin_encl2 _ (3871/2048) (iadd (4741071393/5000000000) (4753319711/5000000000) (imul_nn (1898871037/2000000000) (9494427023/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_nx (-12212399/10000000000) (12212399/10000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-639354667/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-123160057/1000000000) := imul_px (-639354667/5000000000) (-123160057/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3764194927/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (478390169/1250000000) := imul_nn (3764194927/10000000000) (478390169/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (16121268239/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (65326671/40000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22805689823/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2308338313/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (2148035/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2156861/1048576) := imul_nn (2148035/1048576) (2156861/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1051/512) (4413/1048576) (by norm_num) hx7
  have hc7 : (-1168066371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4597640391/10000000000) := cos_encl2 _ (1051/512) (isub (-1168066371/2500000000) (-4597640391/10000000000) (imul_py (-2317486731/5000000000) (-4634932413/10000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-18646011/5000000000) (18646011/5000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8841398013/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8880489659/10000000000) := sin_encl2 _ (1051/512) (iadd (8841398013/10000000000) (8880489659/10000000000) (imul_nn (8860904599/10000000000) (8860983073/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-9753293/5000000000) (9753293/5000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-27176679/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-842851703/5000000000) := imul_px (-27176679/156250000) (-842851703/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1620828673/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (330586991/1000000000) := imul_nn (1620828673/5000000000) (330586991/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (14381960783/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1830745543/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26047347169/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (329865663/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (2295001/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2304807/1048576) := imul_nn (2295001/1048576) (2304807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (4903/1048576) (by norm_num) hx8
  have hc8 : (-733647337/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5793142747/10000000000) := cos_encl2 _ (1123/512) (isub (-733647337/1250000000) (-5793142747/10000000000) (imul_py (-1166238519/2000000000) (-364445553/625000000) pt54.1 hd8.1 (by norm_num)) (imul_px (-37986101/10000000000) (37986101/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4048255479/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (815113151/1000000000) := sin_encl2 _ (1123/512) (iadd (4048255479/5000000000) (815113151/1000000000) (imul_nn (8123776829/10000000000) (8123865639/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-27265871/10000000000) (27265871/10000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2041630337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-991352903/5000000000) := imul_px (-2041630337/10000000000) (-991352903/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2771034651/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (113416873/400000000) := imul_nn (2771034651/10000000000) (113416873/400000000) hp8 hs8 (by norm_num)
  have hS8 : (6170165223/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6331629269/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1440919091/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5844934973/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (1212727/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1217737/524288) := imul_nn (1212727/524288) (1217737/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4747/2048) (2505/524288) (by norm_num) hx9
  have hc9 : (-3415004703/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6759822759/10000000000) := cos_encl2 _ (4747/2048) (isub (-3415004703/5000000000) (-6759822759/10000000000) (imul_py (-6794954863/10000000000) (-3397438651/5000000000) pt55.1 hd9.1 (by norm_num)) (imul_px (-35054543/10000000000) (35054543/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7304247461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (147385251/200000000) := sin_encl2 _ (4747/2048) (iadd (7304247461/10000000000) (147385251/200000000) (imul_nn (7336713133/10000000000) (3668398439/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_nx (-4058209/1250000000) (4058209/1250000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-223792349/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-435445519/2000000000) := imul_px (-223792349/1000000000) (-435445519/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1176288913/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2414615381/10000000000) := imul_nn (1176288913/5000000000) (2414615381/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2525601739/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10486030943/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15585479823/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15819645123/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (2541759/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2552641/1048576) := imul_nn (2541759/1048576) (2552641/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4975/2048) (5441/1048576) (by norm_num) hx10
  have hc10 : (-7601913201/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7533976587/10000000000) := cos_encl2 _ (4975/2048) (isub (-7601913201/10000000000) (-7533976587/10000000000) (imul_py (-7567995837/10000000000) (-7567893951/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-8479341/2500000000) (8479341/2500000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6497112029/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1643934953/2500000000) := sin_encl2 _ (4975/2048) (iadd (6497112029/10000000000) (1643934953/2500000000) (imul_nn (6536381921/10000000000) (40852937/62500000) pt56.2 hd10.1 (by norm_num)) (imul_nx (-9817473/2500000000) (9817473/2500000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1180539673/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-287282429/1250000000) := imul_px (-1180539673/5000000000) (-287282429/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (495490291/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1021180001/5000000000) := imul_nn (495490291/2500000000) (1021180001/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (774132761/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8187771511/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3315292081/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4210206281/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (1323273/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1328887/524288) := imul_nn (1323273/524288) (1328887/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1295/512) (2807/524288) (by norm_num) hx11
  have hc11 : (-8214078397/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-203810449/250000000) := cos_encl2 _ (1295/512) (isub (-8214078397/10000000000) (-203810449/250000000) (imul_py (-4091653411/5000000000) (-1636637907/2000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-1230863/400000000) (1230863/400000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5703581583/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (46330317/80000000) := sin_encl2 _ (1295/512) (iadd (5703581583/10000000000) (46330317/80000000) (imul_nn (359212151/625000000) (718434599/1250000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-43812833/10000000000) (43812833/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2430674457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2367653373/10000000000) := imul_px (-2430674457/10000000000) (-2367653373/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (51764183/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1713733311/10000000000) := imul_nn (51764183/312500000) (1713733311/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (5310653153/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2910059069/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17404687333/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35395383559/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (2742617/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2754215/1048576) := imul_nn (2742617/1048576) (2754215/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (671/256) (5799/1048576) (by norm_num) hx12
  have hc12 : (-8703214953/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8648075903/10000000000) := cos_encl2 _ (671/256) (isub (-8703214953/10000000000) (-8648075903/10000000000) (imul_py (-1735142353/2000000000) (-8675579091/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-6875797/2500000000) (6875797/2500000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4925074501/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (313819383/625000000) := sin_encl2 _ (671/256) (iadd (4925074501/10000000000) (313819383/625000000) (imul_nn (310815893/625000000) (4973130341/10000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-47979787/10000000000) (47979787/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-492819829/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-600352607/2500000000) := imul_px (-492819829/2000000000) (-600352607/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (683800963/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (71080131/500000000) := imul_nn (683800963/5000000000) (71080131/500000000) hp12 hs12 (by norm_num)
  have hS12 : (355819251/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (341870771/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2261061037/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36816986179/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-841322601/5000000000) (-1378799597/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38084746841/10000000000) (38916704923/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1478459487/500000000) (-1801057821/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6832911899/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (872098019/1000000000) := iadd (6832911899/10000000000) (872098019/1000000000) (iadd (36402101639/10000000000) (18768952663/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1498332627/5000000000) (722736177/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3624172077/2000000000) (-4380805759/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (2051402889/1250000000) (213240393/125000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (69213137/200000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2661659079/5000000000) := isub (69213137/200000000) (2661659079/5000000000) (isub (2051988829/1000000000) (2173454127/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6832911899/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (69213137/200000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (65/128) (33/64) (1353/1280) (1187513/4194304) (6832911899/10000000000) (69213137/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1353/1280) ≤ t) (h4 : t ≤ (2717/2560)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1353/1280) ≤ t ∧ t ≤ (2717/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192067/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (192957/262144) := imul_nn (192067/262144) (192957/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (47/64) (445/262144) (by norm_num) hx2
  have hc2 : (231597217/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (743387287/1000000000) := cos_encl2 _ (47/64) (isub (231597217/312500000) (743387287/1000000000) (imul_nn (7422486559/10000000000) (1484499451/2000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-2275123/2000000000) (2275123/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6688624159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3356916897/5000000000) := sin_encl2 _ (47/64) (iadd (6688624159/10000000000) (3356916897/5000000000) (imul_nn (1675306037/2500000000) (1340246761/2000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-12599989/10000000000) (12599989/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2606072103/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5256543157/10000000000) := imul_nn (2606072103/5000000000) (5256543157/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1176007009/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4747398523/10000000000) := imul_nn (1176007009/2500000000) (4747398523/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7606072103/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15256543157/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1176007009/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4747398523/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (304391/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (305657/262144) := imul_nn (304391/262144) (305657/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2383/2048) (633/262144) (by norm_num) hx3
  have hc3 : (49230217/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (995693427/2500000000) := cos_encl2 _ (2383/2048) (isub (49230217/125000000) (995693427/2500000000) (imul_nn (12376843/31250000) (990150327/2500000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-55431/25000000) (55431/25000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2293163829/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9191809443/10000000000) := sin_encl2 _ (2383/2048) (iadd (2293163829/2500000000) (9191809443/10000000000) (imul_nn (4591109497/5000000000) (1836449153/2000000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-4781839/5000000000) (4781839/5000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2254413141/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (143716009/625000000) := imul_nn (2254413141/10000000000) (143716009/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2625287367/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1061379041/2000000000) := imul_nn (2625287367/5000000000) (1061379041/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17466557347/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17555999301/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (995460277/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (314196679/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (12003/8192) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (12053/8192) := imul_nn (12003/8192) (12053/8192) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3007/2048) (25/8192) (by norm_num) hx4
  have hc4 : (993188323/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1053907687/10000000000) := cos_encl2 _ (3007/2048) (isub (993188323/10000000000) (1053907687/10000000000) (imul_nn (1023545621/10000000000) (1023550389/10000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-15178649/5000000000) (15178649/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4972154679/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9950602937/10000000000) := sin_encl2 _ (3007/2048) (iadd (4972154679/5000000000) (9950602937/10000000000) (imul_nn (4973716493/5000000000) (9947479309/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-780907/2500000000) (780907/2500000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (98248947/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52695397/1000000000) := imul_nn (98248947/2000000000) (52695397/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4918593493/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (995060531/2000000000) := imul_nn (4918593493/10000000000) (995060531/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (8978901041/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18082953271/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14873196263/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15029596383/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1783667/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1791117/1048576) := imul_nn (1783667/1048576) (1791117/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3491/2048) (3725/1048576) (by norm_num) hx5
  have hc5 : (-342288491/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1298731771/10000000000) := cos_encl2 _ (3491/2048) (isub (-342288491/2500000000) (-1298731771/10000000000) (imul_py (-1333947077/10000000000) (-666969329/5000000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-35206887/10000000000) (35206887/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (990582861/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9915368673/10000000000) := sin_encl2 _ (3491/2048) (iadd (990582861/1000000000) (9915368673/10000000000) (imul_nn (9910567373/10000000000) (991062991/1000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-4738763/10000000000) (4738763/10000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-122460901/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-573553113/10000000000) := imul_px (-122460901/2000000000) (-573553113/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (273416679/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (886857879/2000000000) := imul_nn (273416679/625000000) (886857879/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (17345497577/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8754700079/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19247863127/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9731942889/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (992973/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (997171/524288) := imul_nn (992973/524288) (997171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3887/2048) (2099/524288) (by norm_num) hx6
  have hc6 : (-3251394163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1587772381/5000000000) := cos_encl2 _ (3887/2048) (isub (-3251394163/10000000000) (-1587772381/5000000000) (imul_py (-160674117/500000000) (-642691317/2000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-37911823/10000000000) (37911823/10000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4728334893/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (296327381/312500000) := sin_encl2 _ (3887/2048) (iadd (4728334893/5000000000) (296327381/312500000) (imul_nn (9469535043/10000000000) (1893922187/2000000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-12865257/10000000000) (12865257/10000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-265475309/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-255677861/2000000000) := imul_px (-265475309/2000000000) (-255677861/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (23793763/62500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3871205967/10000000000) := imul_nn (23793763/62500000) (3871205967/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2002265129/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16231010853/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23054865207/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4667018349/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2156733/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2165571/1048576) := imul_nn (2156733/1048576) (2165571/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4221/2048) (4419/1048576) (by norm_num) hx7
  have hc7 : (-4745545319/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4671144907/10000000000) := cos_encl2 _ (4221/2048) (isub (-4745545319/10000000000) (-4671144907/10000000000) (imul_py (-4708366019/10000000000) (-4708324207/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-371793/100000000) (371793/100000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8802283593/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8842046747/10000000000) := sin_encl2 _ (4221/2048) (iadd (8802283593/10000000000) (8842046747/10000000000) (imul_nn (4411062999/5000000000) (4411102171/5000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-3968481/2000000000) (3968481/2000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-896824107/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-869444457/5000000000) := imul_px (-896824107/5000000000) (-869444457/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (327675413/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1670990401/5000000000) := imul_nn (327675413/1000000000) (1670990401/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7112236409/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14492121939/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26331619337/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26677072547/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1152403/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1157229/524288) := imul_nn (1152403/524288) (1157229/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4511/2048) (2413/524288) (by norm_num) hx8
  have hc8 : (-5943447421/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5869106957/10000000000) := cos_encl2 _ (4511/2048) (isub (-5943447421/10000000000) (-5869106957/10000000000) (imul_py (-5906308467/10000000000) (-5906245911/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-18569477/5000000000) (18569477/5000000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4021074991/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4048301109/5000000000) := sin_encl2 _ (4511/2048) (iadd (4021074991/5000000000) (4048301109/5000000000) (imul_nn (8069333367/10000000000) (8069418833/10000000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-5436677/2000000000) (5436677/2000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1050663419/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-127600227/625000000) := imul_px (-1050663419/5000000000) (-127600227/625000000) hp8 hc8 (by norm_num)
  have hi8 : (111900381/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (715645581/2500000000) := imul_nn (111900381/400000000) (715645581/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (606157299/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12450518307/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14564564431/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29539654871/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2435129/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2445255/1048576) := imul_nn (2435129/1048576) (2445255/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2383/1024) (5063/1048576) (by norm_num) hx9
  have hc9 : (-1379569387/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6827527979/10000000000) := cos_encl2 _ (2383/1024) (isub (-1379569387/2000000000) (-6827527979/10000000000) (imul_py (-6862727457/10000000000) (-6862647457/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-17559739/5000000000) (17559739/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7240221771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (292263171/400000000) := sin_encl2 _ (2383/1024) (iadd (7240221771/10000000000) (292263171/400000000) (imul_nn (7273358129/10000000000) (7273442917/10000000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-16568179/5000000000) (16568179/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2299283409/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2237108389/10000000000) := imul_px (-2299283409/10000000000) (-2237108389/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (296541459/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2435527587/10000000000) := imul_nn (296541459/1250000000) (2435527587/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9823862571/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5106704959/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15750730267/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15987591229/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2552133/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2562747/1048576) := imul_nn (2552133/1048576) (2562747/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4995/2048) (5307/1048576) (by norm_num) hx10
  have hc10 : (-76641731/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-237458203/312500000) := cos_encl2 _ (4995/2048) (isub (-76641731/100000000) (-237458203/312500000) (imul_py (-7631466669/10000000000) (-7631368927/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-32706431/10000000000) (32706431/10000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3211773221/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (16252193/25000000) := sin_encl2 _ (4995/2048) (iadd (3211773221/5000000000) (16252193/25000000) (imul_nn (6462170437/10000000000) (1292450641/2000000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-7724799/2000000000) (7724799/2000000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-302953183/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-590016861/2500000000) := imul_px (-302953183/1250000000) (-590016861/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (79803533/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2055758829/10000000000) := imul_nn (79803533/400000000) (2055758829/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (7400237107/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3926671237/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33496548859/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34030941287/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2657773/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2669075/1048576) := imul_nn (2657773/1048576) (2669075/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2601/1024) (5651/1048576) (by norm_num) hx11
  have hc11 : (-8275072813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-65711643/80000000) := cos_encl2 _ (2601/1024) (isub (-8275072813/10000000000) (-65711643/80000000) (imul_py (-4122286979/5000000000) (-824445423/1000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-6099771/2000000000) (6099771/2000000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2807363151/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2851836013/5000000000) := sin_encl2 _ (2601/1024) (iadd (2807363151/5000000000) (2851836013/5000000000) (imul_nn (707394759/1250000000) (88425629/156250000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-4443177/1000000000) (4443177/1000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-124751467/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-607658901/2500000000) := imul_px (-124751467/500000000) (-607658901/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (207685473/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (859861259/5000000000) := imul_nn (207685473/1250000000) (859861259/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (4905207767/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (542270687/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35158032643/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7150132761/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2753949/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2765411/1048576) := imul_nn (2753949/1048576) (2765411/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2695/1024) (5731/1048576) (by norm_num) hx12
  have hc12 : (-4377651117/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1740366469/2000000000) := cos_encl2 _ (2695/1024) (isub (-4377651117/5000000000) (-1740366469/2000000000) (imul_py (-349145299/400000000) (-1091062763/1250000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-26669759/10000000000) (26669759/10000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1207967447/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (985471097/2000000000) := sin_encl2 _ (2695/1024) (iadd (1207967447/2500000000) (985471097/2000000000) (imul_nn (975915239/2000000000) (2439824539/5000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-47706407/10000000000) (47706407/10000000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-631859893/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-24637051/100000000) := imul_px (-631859893/2500000000) (-24637051/100000000) hp12 hc12 (by norm_num)
  have hi12 : (1368022477/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (177800733/1250000000) := imul_nn (1368022477/10000000000) (177800733/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (475553639/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (295900177/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (456575689/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37173069669/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (710733/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (713651/262144) := imul_nn (710733/262144) (713651/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1391/512) (1459/262144) (by norm_num) hx13
  have hc13 : (-285442723/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-227203753/250000000) := cos_encl2 _ (1391/512) (isub (-285442723/312500000) (-227203753/250000000) (imul_py (-9111229187/10000000000) (-9111088069/10000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-22937949/10000000000) (22937949/10000000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (407057351/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (521507131/1250000000) := sin_encl2 _ (1391/512) (iadd (407057351/1000000000) (521507131/1250000000) (imul_nn (2060641681/5000000000) (1030336799/2500000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-12677463/2500000000) (12677463/2500000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2533363511/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-617647827/2500000000) := imul_px (-2533363511/10000000000) (-617647827/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (1106575419/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1157121053/10000000000) := imul_nn (1106575419/10000000000) (1157121053/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-38898829/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (244205231/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37632630539/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (19165095361/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (182817/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (183583/65536) := imul_nn (182817/65536) (183583/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5725/2048) (383/65536) (by norm_num) hx14
  have hc14 : (-9426578409/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4693379257/5000000000) := cos_encl2 _ (5725/2048) (isub (-9426578409/10000000000) (-4693379257/5000000000) (imul_py (-9406748781/10000000000) (-4703294071/5000000000) pt101.1 hd14.1 (by norm_num)) (imul_px (-4957407/2500000000) (4957407/2500000000) pt101.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (3338060519/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (862016683/2500000000) := sin_encl2 _ (5725/2048) (iadd (3338060519/10000000000) (862016683/2500000000) (imul_nn (3393034653/10000000000) (1696546299/5000000000) pt101.2 hd14.1 (by norm_num)) (imul_nx (-27487067/5000000000) (27487067/5000000000) pt101.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2519360411/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1228760497/5000000000) := imul_px (-2519360411/10000000000) (-1228760497/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (27310259/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (460767547/5000000000) := imul_nn (27310259/312500000) (460767547/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2674955727/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-492277633/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38506558827/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4906465727/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (187577/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (188359/65536) := imul_nn (187577/65536) (188359/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2937/1024) (391/65536) (by norm_num) hx15
  have hc15 : (-301394311/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9612225091/10000000000) := cos_encl2 _ (2937/1024) (isub (-301394311/312500000) (-9612225091/10000000000) (imul_py (-1925701441/2000000000) (-4814167919/5000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-16110747/10000000000) (16110747/10000000000) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2642848857/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1378893929/5000000000) := sin_encl2 _ (2937/1024) (iadd (2642848857/10000000000) (1378893929/5000000000) (imul_nn (2700294327/10000000000) (675085597/2500000000) pt102.2 hd15.1 (by norm_num)) (imul_nx (-5744547/1000000000) (5744547/1000000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2490231059/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-485981587/2000000000) := imul_px (-2490231059/10000000000) (-485981587/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (167023747/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (712058167/10000000000) := imul_nn (167023747/2500000000) (712058167/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2582593393/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4399018467/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7834930763/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (39963783983/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (12003/4096) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (12053/4096) := imul_nn (12003/4096) (12053/4096) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3007/1024) (25/4096) (by norm_num) hx16
  have hc16 : (-9802897811/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2444464417/2500000000) := cos_encl2 _ (3007/1024) (isub (-9802897811/10000000000) (-2444464417/2500000000) (imul_py (-9790468921/10000000000) (-4895143279/5000000000) pt103.1 hd16.1 (by norm_num)) (imul_px (-1242889/1000000000) (1242889/1000000000) pt103.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (39531101/200000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2096105543/10000000000) := sin_encl2 _ (3007/1024) (iadd (39531101/200000000) (2096105543/10000000000) (imul_nn (2036311331/10000000000) (1018174631/5000000000) pt103.2 hd16.1 (by norm_num)) (imul_nx (-59756281/10000000000) (59756281/10000000000) pt103.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1225362811/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2392083003/10000000000) := imul_px (-1225362811/5000000000) (-2392083003/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (120887517/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (131006659/2500000000) := imul_nn (120887517/2500000000) (131006659/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-951989051/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-679110147/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (39658203883/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (40487810619/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1570135/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1576617/524288) := imul_nn (1570135/524288) (1576617/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3073/1024) (3241/524288) (by norm_num) hx17
  have hc17 : (-9909962243/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1978489063/2000000000) := cos_encl2 _ (3073/1024) (isub (-9909962243/10000000000) (-1978489063/2000000000) (imul_py (-9901298371/10000000000) (-9901109187/10000000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-135373/156250000) (135373/156250000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (134029771/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (731369269/5000000000) := sin_encl2 _ (3073/1024) (iadd (134029771/1000000000) (731369269/5000000000) (imul_nn (700752367/5000000000) (700765757/5000000000) pt104.2 hd17.1 (by norm_num)) (imul_nx (-3825439/625000000) (3825439/625000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2403520323/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1173372957/5000000000) := imul_px (-2403520323/10000000000) (-1173372957/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (79488389/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (177383209/5000000000) := imul_nn (79488389/2500000000) (177383209/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-10019432731/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1142230923/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (39976157439/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (40842577037/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18 : (3203623/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3216857/1048576) := imul_nn (3203623/1048576) (3216857/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3135/1024) (6617/1048576) (by norm_num) hx18
  have hc18 : (-2493252267/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9962715911/10000000000) := cos_encl2 _ (3135/1024) (isub (-2493252267/2500000000) (-9962715911/10000000000) (imul_py (-4983980863/5000000000) (-9967763253/10000000000) pt105.1 hd18.1 (by norm_num)) (imul_px (-2523671/5000000000) (2523671/5000000000) pt105.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (92114813/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (862739339/10000000000) := sin_encl2 _ (3135/1024) (iadd (92114813/1250000000) (862739339/10000000000) (imul_nn (399910479/5000000000) (159967377/2000000000) pt105.2 hd18.1 (by norm_num)) (imul_nx (-31451227/5000000000) (31451227/5000000000) pt105.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-146916383/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2295801927/10000000000) := imul_px (-146916383/625000000) (-2295801927/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (21226879/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (203349729/10000000000) := imul_nn (21226879/1250000000) (203349729/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-12370094859/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-11433649311/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (40145972471/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (20522963383/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp107 rp108 h1 h2
  have hx19 : (3263471/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3276817/1048576) := imul_nn (3263471/1048576) (3276817/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6387/2048) (6673/1048576) (by norm_num) hx19
  have hc19 : (-9998828591/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9995706621/10000000000) := cos_encl2 _ (6387/2048) (isub (-9998828591/10000000000) (-9995706621/10000000000) (imul_py (-9997368827/10000000000) (-1999433277/2000000000) pt106.1 hd19.1 (by norm_num)) (imul_px (-364941/2500000000) (364941/2500000000) pt106.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (16575639/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (146502461/5000000000) := sin_encl2 _ (6387/2048) (iadd (16575639/1000000000) (146502461/5000000000) (imul_nn (229378333/10000000000) (229382979/10000000000) pt106.2 hd19.1 (by norm_num)) (imul_nx (-63621943/10000000000) (63621943/10000000000) pt106.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-573472549/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-560255509/2500000000) := imul_px (-573472549/2500000000) (-560255509/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (37162327/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (33609993/5000000000) := imul_nn (37162327/10000000000) (33609993/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2932797011/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-13674671347/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (20091567399/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (321196459/78125000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (6730502303/10000000000) (458249533/625000000) hM hS19 (by norm_num)
  have e2 := imul_nn (10618707301/2500000000) (10908634739/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-10895978431/2500000000) (-10644854671/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (5621417783/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (10483891/12500000) := iadd (5621417783/10000000000) (10483891/12500000) (iadd (49205331507/10000000000) (12741632871/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3890824941/2500000000) (-14454554947/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-321196459/156250000) (-9888818329/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (706084213/10000000000) (638589867/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (73428929/250000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (674491777/1250000000) := isub (73428929/250000000) (674491777/1250000000) (isub (2107168447/5000000000) (6102018429/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5621417783/10000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (73428929/250000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (1/2) (65/128) (2717/2560) (15035/65536) (5621417783/10000000000) (73428929/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (2717/2560) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2717/2560) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp110 rp111 h1 h2
  have hx2 : (771391/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (774849/1048576) := imul_nn (771391/1048576) (774849/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (755/1024) (1729/1048576) (by norm_num) hx2
  have hc2 : (147834747/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7413918401/10000000000) := cos_encl2 _ (755/1024) (isub (147834747/200000000) (7413918401/10000000000) (imul_nn (7402822843/10000000000) (1850708227/2500000000) pt109.1 hd2.1 (by norm_num)) (imul_px (-11085493/10000000000) (11085493/10000000000) pt109.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6710734919/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3367578583/5000000000) := sin_encl2 _ (755/1024) (iadd (6710734919/10000000000) (3367578583/5000000000) (imul_nn (210091921/312500000) (6722950613/10000000000) pt109.2 hd2.1 (by norm_num)) (imul_px (-12206553/10000000000) (12206553/10000000000) pt109.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (325788353/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5242433213/10000000000) := imul_nn (325788353/625000000) (5242433213/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (591546797/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1190619107/2500000000) := imul_nn (591546797/1250000000) (1190619107/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (950788353/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15242433213/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (591546797/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1190619107/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp113 rp114 h1 h2
  have hx3 : (1222627/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1227805/1048576) := imul_nn (1222627/1048576) (1227805/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2393/2048) (2589/1048576) (by norm_num) hx3
  have hc3 : (3892988131/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (984609527/2500000000) := cos_encl2 _ (2393/2048) (isub (3892988131/10000000000) (984609527/2500000000) (imul_nn (3915707151/10000000000) (244732443/625000000) pt112.1 hd3.1 (by norm_num)) (imul_px (-1135951/500000000) (1135951/500000000) pt112.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1838355779/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4605571629/5000000000) := sin_encl2 _ (2393/2048) (iadd (1838355779/2000000000) (4605571629/5000000000) (imul_nn (2300361763/2500000000) (9201475101/10000000000) pt112.2 hd3.1 (by norm_num)) (imul_px (-9668157/10000000000) (9668157/10000000000) pt112.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1118996107/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1136929483/5000000000) := imul_nn (1118996107/5000000000) (1136929483/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1321037267/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (664757199/1250000000) := imul_nn (1321037267/2500000000) (664757199/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8725302931/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17516292179/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2504130861/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (504026701/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp116 rp117 h1 h2
  have hx4 : (771213/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (771213/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3019/2048) (1651/524288) (by norm_num) hx4
  have hc4 : (233474767/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (39863617/400000000) := cos_encl2 _ (3019/2048) (isub (233474767/2500000000) (39863617/400000000) (imul_nn (965242353/10000000000) (48262357/500000000) pt115.1 hd4.1 (by norm_num)) (imul_px (-6268657/2000000000) (6268657/2000000000) pt115.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4975108467/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2489086369/2500000000) := sin_encl2 _ (3019/2048) (iadd (4975108467/5000000000) (2489086369/2500000000) (imul_nn (9953256529/10000000000) (9953305881/10000000000) pt115.2 hd4.1 (by norm_num)) (imul_px (-607919/2000000000) (607919/2000000000) pt115.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (116106897/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (124573833/2500000000) := imul_nn (116106897/2500000000) (124573833/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4948238423/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (199126957/400000000) := imul_nn (4948238423/10000000000) (199126957/400000000) hp4 hs4 (by norm_num)
  have hS4 : (358300669/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18014587511/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14964761867/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3011741589/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp119 rp120 h1 h2
  have hx5 : (55961/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55961/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3505/2048) (119/32768) (by norm_num) hx5
  have hc5 : (-287524247/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1365697179/10000000000) := cos_encl2 _ (3505/2048) (isub (-287524247/2000000000) (-1365697179/10000000000) (imul_py (-1401663829/10000000000) (-280330917/2000000000) pt118.1 hd5.1 (by norm_num)) (imul_px (-17978703/5000000000) (17978703/5000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896124077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238296239/1250000000) := sin_encl2 _ (3505/2048) (iadd (9896124077/10000000000) (1238296239/1250000000) (imul_nn (2475303587/2500000000) (9901279641/10000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-5090271/10000000000) (5090271/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-642924011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-303465207/5000000000) := imul_px (-642924011/10000000000) (-303465207/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4397943247/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2215132513/5000000000) := imul_nn (4397943247/10000000000) (2215132513/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17272109439/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17407657097/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9681352557/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19488972971/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp122 rp123 h1 h2
  have hx6 : (498389/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (500523/262144) := imul_nn (498389/262144) (500523/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1951/1024) (1067/262144) (by norm_num) hx6
  have hc6 : (-664240037/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-81106967/250000000) := cos_encl2 _ (1951/1024) (isub (-664240037/2000000000) (-81106967/250000000) (imul_py (-328275303/1000000000) (-656545167/2000000000) pt121.1 hd6.1 (by norm_num)) (imul_px (-7689431/2000000000) (7689431/2000000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4716190463/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891836527/2000000000) := sin_encl2 _ (1951/1024) (iadd (4716190463/5000000000) (1891836527/2000000000) (imul_nn (9445742657/10000000000) (1180727613/1250000000) pt121.2 hd6.1 (by norm_num)) (imul_nx (-13361731/10000000000) (13361731/10000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-169484343/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1315233019/10000000000) := imul_px (-169484343/1250000000) (-1315233019/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (382389433/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3861696409/10000000000) := imul_nn (382389433/1000000000) (3861696409/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3183246939/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8046212039/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5796649861/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1167533469/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp125 rp126 h1 h2
  have hx7 : (2165373/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2174339/1048576) := imul_nn (2165373/1048576) (2174339/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2119/1024) (4483/1048576) (by norm_num) hx7
  have hc7 : (-4818983531/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4743841083/10000000000) := cos_encl2 _ (2119/1024) (isub (-4818983531/10000000000) (-4743841083/10000000000) (imul_py (-4781434157/10000000000) (-4781390457/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-18774687/5000000000) (18774687/5000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4381147649/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8803259909/10000000000) := sin_encl2 _ (2119/1024) (iadd (4381147649/5000000000) (8803259909/10000000000) (imul_nn (8782737469/10000000000) (4391408869/5000000000) pt124.2 hd7.1 (by norm_num)) (imul_nx (-20442171/10000000000) (20442171/10000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1821405259/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-177942533/1000000000) := imul_px (-1821405259/10000000000) (-177942533/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (657351287/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (13309283/40000000) := imul_nn (657351287/2000000000) (13309283/40000000) hp7 hs7 (by norm_num)
  have hS7 : (3523707359/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3578249687/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26473355879/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2667799013/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp128 rp129 h1 h2
  have hx8 : (2314151/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2323545/1048576) := imul_nn (2314151/1048576) (2323545/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4529/2048) (4697/1048576) (by norm_num) hx8
  have hc8 : (-6012914357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5941029793/10000000000) := cos_encl2 _ (4529/2048) (isub (-6012914357/10000000000) (-5941029793/10000000000) (imul_py (-2988501029/5000000000) (-1494235523/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_px (-35912299/10000000000) (35912299/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (159806861/200000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (160879407/200000000) := sin_encl2 _ (4529/2048) (iadd (159806861/200000000) (160879407/200000000) (imul_nn (8017116483/10000000000) (8017196917/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-26773433/10000000000) (26773433/10000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1062943559/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-26043473/125000000) := imul_px (-1062943559/5000000000) (-26043473/125000000) hp8 hc8 (by norm_num)
  have hi8 : (2802157751/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1421987071/5000000000) := imul_nn (2802157751/10000000000) (1421987071/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5984471159/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3057380227/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2927551363/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1845122767/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp131 rp132 h1 h2
  have hx9 : (1222627/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1227805/524288) := imul_nn (1222627/524288) (1227805/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2393/1024) (2589/524288) (by norm_num) hx9
  have hc9 : (-6969013327/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6897759749/10000000000) := cos_encl2 _ (2393/1024) (isub (-6969013327/10000000000) (-6897759749/10000000000) (imul_py (-6933428807/10000000000) (-6933344269/10000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-889613/250000000) (889613/250000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1792938083/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (22625989/31250000) := sin_encl2 _ (2393/1024) (iadd (1792938083/2500000000) (22625989/31250000) (imul_nn (288239619/400000000) (7206078337/10000000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-34238143/10000000000) (34238143/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2323005551/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-455920467/2000000000) := imul_px (-2323005551/10000000000) (-455920467/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2370152623/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1206719989/5000000000) := imul_nn (2370152623/10000000000) (1206719989/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9645936767/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9949918573/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31645666253/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (127741617/40000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp134 rp135 h1 h2
  have hx10 : (2562477/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2572883/1048576) := imul_nn (2562477/1048576) (2572883/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5015/2048) (5203/1048576) (by norm_num) hx10
  have hc10 : (-3862951943/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-383121041/500000000) := cos_encl2 _ (5015/2048) (isub (-3862951943/5000000000) (-383121041/500000000) (imul_py (-3847104857/5000000000) (-480882187/625000000) pt133.1 hd10.1 (by norm_num)) (imul_px (-7923543/2500000000) (7923543/2500000000) pt133.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6349163153/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51404789/80000000) := sin_encl2 _ (5015/2048) (iadd (6349163153/10000000000) (51404789/80000000) (imul_nn (1596835393/2500000000) (3193710103/5000000000) pt133.2 hd10.1 (by norm_num)) (imul_nx (-38178419/10000000000) (38178419/10000000000) pt133.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1221573231/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-600343193/2500000000) := imul_px (-1221573231/5000000000) (-600343193/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (994901473/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2031953643/10000000000) := imul_nn (994901473/5000000000) (2031953643/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1440558061/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7548545801/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33635469199/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33967357893/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp137 rp138 h1 h2
  have hx11 : (2668577/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2679775/1048576) := imul_nn (2668577/1048576) (2679775/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5223/2048) (5599/1048576) (by norm_num) hx11
  have hc11 : (-1041491757/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8272285261/10000000000) := cos_encl2 _ (5223/2048) (isub (-1041491757/1250000000) (-8272285261/10000000000) (imul_py (-2075542209/2500000000) (-8302050481/10000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-1488261/500000000) (1488261/500000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5529995221/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2809367793/5000000000) := sin_encl2 _ (5223/2048) (iadd (5529995221/10000000000) (2809367793/5000000000) (imul_nn (5574325669/10000000000) (2787202569/5000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-2770653/625000000) (2770653/625000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2512173657/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2470933373/10000000000) := imul_px (-2512173657/10000000000) (-2470933373/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (25809543/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1694113207/10000000000) := imul_nn (25809543/156250000) (1694113207/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (586327081/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1269403107/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35287279951/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (356614711/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp140 rp141 h1 h2
  have hx12 : (2765281/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2776607/1048576) := imul_nn (2765281/1048576) (2776607/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1353/512) (5663/1048576) (by norm_num) hx12
  have hc12 : (-2201597843/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8754572493/10000000000) := cos_encl2 _ (1353/512) (isub (-2201597843/2500000000) (-8754572493/10000000000) (imul_py (-8780545959/10000000000) (-4390208953/5000000000) pt139.1 hd12.1 (by norm_num)) (imul_px (-25845413/10000000000) (25845413/10000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4738114219/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2416512729/5000000000) := sin_encl2 _ (1353/512) (iadd (4738114219/10000000000) (2416512729/5000000000) (imul_nn (2392767471/5000000000) (957120947/2000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-47420723/10000000000) (47420723/10000000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-79443367/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-500562759/2000000000) := imul_px (-79443367/312500000) (-500562759/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1354562731/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (697587557/5000000000) := imul_nn (1354562731/10000000000) (697587557/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (268553613/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2574798633/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18320921341/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18528323107/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp143 rp144 h1 h2
  have hx13 : (1427009/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1433023/524288) := imul_nn (1427009/524288) (1433023/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2793/1024) (3007/524288) (by norm_num) hx13
  have hc13 : (-4589024897/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9131749493/10000000000) := cos_encl2 _ (2793/1024) (isub (-4589024897/5000000000) (-9131749493/10000000000) (imul_py (-2288743733/2500000000) (-1830964871/2000000000) pt142.1 hd13.1 (by norm_num)) (imul_px (-11537431/5000000000) (11537431/5000000000) pt142.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1985331583/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4075744177/10000000000) := sin_encl2 _ (2793/1024) (iadd (1985331583/5000000000) (4075744177/10000000000) (imul_nn (804634117/2000000000) (2011618379/5000000000) pt142.2 hd13.1 (by norm_num)) (imul_nx (-52507419/10000000000) (52507419/10000000000) pt142.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2545534377/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-313430121/1250000000) := imul_px (-2545534377/10000000000) (-313430121/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (545142171/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (565204327/5000000000) := imul_nn (545142171/5000000000) (565204327/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-397105473/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (13471533/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2358257939/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9546763717/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-33678833/10000000000) (198552737/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (20023083813/5000000000) (5086635043/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-33091946901/10000000000) (-4074591573/1250000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1730135473/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8294900497/10000000000) := iadd (1730135473/2500000000) (8294900497/10000000000) (iadd (40012488793/10000000000) (40891633081/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5289569/125000000) (17944503/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-9546763717/5000000000) (-1871867239/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (7086848223/5000000000) (7347656251/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (56253037/156250000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (4991609/10000000) := isub (56253037/156250000) (4991609/10000000) (isub (1829550687/1000000000) (9582652723/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1730135473/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (56253037/156250000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (129/256) (341/320) (4653165/16777216) (1730135473/2500000000) (56253037/156250000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2717/2560) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2717/2560) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp145 rp146 h1 h2
  have hx2 : (771391/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (774849/1048576) := imul_nn (771391/1048576) (774849/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (755/1024) (1729/1048576) (by norm_num) hx2
  have hc2 : (147834747/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7413918401/10000000000) := cos_encl2 _ (755/1024) (isub (147834747/200000000) (7413918401/10000000000) (imul_nn (7402822843/10000000000) (1850708227/2500000000) pt109.1 hd2.1 (by norm_num)) (imul_px (-11085493/10000000000) (11085493/10000000000) pt109.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6710734919/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3367578583/5000000000) := sin_encl2 _ (755/1024) (iadd (6710734919/10000000000) (3367578583/5000000000) (imul_nn (210091921/312500000) (6722950613/10000000000) pt109.2 hd2.1 (by norm_num)) (imul_px (-12206553/10000000000) (12206553/10000000000) pt109.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5198518993/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5228257817/10000000000) := imul_nn (5198518993/10000000000) (5228257817/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (943915653/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2374799411/5000000000) := imul_nn (943915653/2000000000) (2374799411/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15198518993/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15228257817/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (943915653/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2374799411/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp147 rp148 h1 h2
  have hx3 : (1222627/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1227805/1048576) := imul_nn (1222627/1048576) (1227805/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2393/2048) (2589/1048576) (by norm_num) hx3
  have hc3 : (3892988131/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (984609527/2500000000) := cos_encl2 _ (2393/2048) (isub (3892988131/10000000000) (984609527/2500000000) (imul_nn (3915707151/10000000000) (244732443/625000000) pt112.1 hd3.1 (by norm_num)) (imul_px (-1135951/500000000) (1135951/500000000) pt112.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1838355779/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4605571629/5000000000) := sin_encl2 _ (2393/2048) (iadd (1838355779/2000000000) (4605571629/5000000000) (imul_nn (2300361763/2500000000) (9201475101/10000000000) pt112.2 hd3.1 (by norm_num)) (imul_px (-9668157/10000000000) (9668157/10000000000) pt112.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2228408723/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2264121569/10000000000) := imul_nn (2228408723/10000000000) (2264121569/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5261521377/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1059056791/2000000000) := imul_nn (5261521377/10000000000) (1059056791/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4356731929/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8746189693/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4990549821/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10044882777/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4 : (771213/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (771213/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3019/2048) (1651/524288) (by norm_num) hx4
  have hc4 : (233474767/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (39863617/400000000) := cos_encl2 _ (3019/2048) (isub (233474767/2500000000) (39863617/400000000) (imul_nn (965242353/10000000000) (48262357/500000000) pt115.1 hd4.1 (by norm_num)) (imul_px (-6268657/2000000000) (6268657/2000000000) pt115.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4975108467/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2489086369/2500000000) := sin_encl2 _ (3019/2048) (iadd (4975108467/5000000000) (2489086369/2500000000) (imul_nn (9953256529/10000000000) (9953305881/10000000000) pt115.2 hd4.1 (by norm_num)) (imul_px (-607919/2000000000) (607919/2000000000) pt115.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (461919447/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (495604269/10000000000) := imul_nn (461919447/10000000000) (495604269/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4921515463/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (618911139/1250000000) := imul_nn (4921515463/10000000000) (618911139/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (17888847163/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3597596731/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2980523021/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14996171889/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp151 rp152 h1 h2
  have hx5 : (55961/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55961/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3505/2048) (119/32768) (by norm_num) hx5
  have hc5 : (-287524247/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1365697179/10000000000) := cos_encl2 _ (3505/2048) (isub (-287524247/2000000000) (-1365697179/10000000000) (imul_py (-1401663829/10000000000) (-280330917/2000000000) pt118.1 hd5.1 (by norm_num)) (imul_px (-17978703/5000000000) (17978703/5000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896124077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238296239/1250000000) := sin_encl2 _ (3505/2048) (iadd (9896124077/10000000000) (1238296239/1250000000) (imul_nn (2475303587/2500000000) (9901279641/10000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-5090271/10000000000) (5090271/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-319447331/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-603126747/10000000000) := imul_px (-319447331/5000000000) (-603126747/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2185190547/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4402499559/10000000000) := imul_nn (2185190547/5000000000) (4402499559/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17249952501/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4346214227/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19272996199/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2424833931/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6 : (498389/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (500523/262144) := imul_nn (498389/262144) (500523/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1951/1024) (1067/262144) (by norm_num) hx6
  have hc6 : (-664240037/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-81106967/250000000) := cos_encl2 _ (1951/1024) (isub (-664240037/2000000000) (-81106967/250000000) (imul_py (-328275303/1000000000) (-656545167/2000000000) pt121.1 hd6.1 (by norm_num)) (imul_px (-7689431/2000000000) (7689431/2000000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4716190463/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891836527/2000000000) := sin_encl2 _ (1951/1024) (iadd (4716190463/5000000000) (1891836527/2000000000) (imul_nn (9445742657/10000000000) (1180727613/1250000000) pt121.2 hd6.1 (by norm_num)) (imul_nx (-13361731/10000000000) (13361731/10000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-673209023/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-65302987/500000000) := imul_px (-673209023/5000000000) (-65302987/500000000) hp6 hc6 (by norm_num)
  have hi6 : (759444807/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3834762583/10000000000) := imul_nn (759444807/2000000000) (3834762583/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3180706891/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1004924823/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11535110117/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23233434031/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp155 rp156 h1 h2
  have hx7 : (2165373/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2174339/1048576) := imul_nn (2165373/1048576) (2174339/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2119/1024) (4483/1048576) (by norm_num) hx7
  have hc7 : (-4818983531/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4743841083/10000000000) := cos_encl2 _ (2119/1024) (isub (-4818983531/10000000000) (-4743841083/10000000000) (imul_py (-4781434157/10000000000) (-4781390457/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-18774687/5000000000) (18774687/5000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4381147649/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8803259909/10000000000) := sin_encl2 _ (2119/1024) (iadd (4381147649/5000000000) (8803259909/10000000000) (imul_nn (8782737469/10000000000) (4391408869/5000000000) pt124.2 hd7.1 (by norm_num)) (imul_nx (-20442171/10000000000) (20442171/10000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1807612867/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-70638037/400000000) := imul_px (-1807612867/10000000000) (-70638037/400000000) hp7 hc7 (by norm_num)
  have hi7 : (1630934007/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (206382811/625000000) := imul_nn (1630934007/5000000000) (206382811/625000000) hp7 hs7 (by norm_num)
  have hS7 : (3523980397/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14312846243/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3291511031/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26535559007/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8 : (2314151/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2323545/1048576) := imul_nn (2314151/1048576) (2323545/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4529/2048) (4697/1048576) (by norm_num) hx8
  have hc8 : (-6012914357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5941029793/10000000000) := cos_encl2 _ (4529/2048) (isub (-6012914357/10000000000) (-5941029793/10000000000) (imul_py (-2988501029/5000000000) (-1494235523/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_px (-35912299/10000000000) (35912299/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (159806861/200000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (160879407/200000000) := sin_encl2 _ (4529/2048) (iadd (159806861/200000000) (160879407/200000000) (imul_nn (8017116483/10000000000) (8017196917/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-26773433/10000000000) (26773433/10000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-42173781/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2066622417/10000000000) := imul_px (-42173781/200000000) (-2066622417/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2779488177/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (282096687/1000000000) := imul_nn (2779488177/10000000000) (282096687/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (5993616269/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6123111913/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1164463057/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29356525877/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp159 rp160 h1 h2
  have hx9 : (1222627/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1227805/524288) := imul_nn (1222627/524288) (1227805/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2393/1024) (2589/524288) (by norm_num) hx9
  have hc9 : (-6969013327/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6897759749/10000000000) := cos_encl2 _ (2393/1024) (isub (-6969013327/10000000000) (-6897759749/10000000000) (imul_py (-6933428807/10000000000) (-6933344269/10000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-889613/250000000) (889613/250000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1792938083/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (22625989/31250000) := sin_encl2 _ (2393/1024) (iadd (1792938083/2500000000) (22625989/31250000) (imul_nn (288239619/400000000) (7206078337/10000000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-34238143/10000000000) (34238143/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2303152613/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2260120537/10000000000) := imul_px (-2303152613/10000000000) (-2260120537/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2349896969/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2392814167/10000000000) := imul_nn (2349896969/10000000000) (2392814167/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (387363197/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9986103289/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15730736697/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7937335011/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10 : (2562477/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2572883/1048576) := imul_nn (2562477/1048576) (2572883/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5015/2048) (5203/1048576) (by norm_num) hx10
  have hc10 : (-3862951943/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-383121041/500000000) := cos_encl2 _ (5015/2048) (isub (-3862951943/5000000000) (-383121041/500000000) (imul_py (-3847104857/5000000000) (-480882187/625000000) pt133.1 hd10.1 (by norm_num)) (imul_px (-7923543/2500000000) (7923543/2500000000) pt133.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6349163153/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51404789/80000000) := sin_encl2 _ (5015/2048) (iadd (6349163153/10000000000) (51404789/80000000) (imul_nn (1596835393/2500000000) (3193710103/5000000000) pt133.2 hd10.1 (by norm_num)) (imul_nx (-38178419/10000000000) (38178419/10000000000) pt133.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2421270421/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-594967533/2500000000) := imul_px (-2421270421/10000000000) (-594967533/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (197198563/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25171993/125000000) := imul_nn (197198563/1000000000) (25171993/125000000) hp10 hs10 (by norm_num)
  have hS10 : (226962797/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7606233157/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2089591189/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8440774871/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp163 rp164 h1 h2
  have hx11 : (2668577/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2679775/1048576) := imul_nn (2668577/1048576) (2679775/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5223/2048) (5599/1048576) (by norm_num) hx11
  have hc11 : (-1041491757/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8272285261/10000000000) := cos_encl2 _ (5223/2048) (isub (-1041491757/1250000000) (-8272285261/10000000000) (imul_py (-2075542209/2500000000) (-8302050481/10000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-1488261/500000000) (1488261/500000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5529995221/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2809367793/5000000000) := sin_encl2 _ (5223/2048) (iadd (5529995221/10000000000) (2809367793/5000000000) (imul_nn (5574325669/10000000000) (2787202569/5000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-2770653/625000000) (2770653/625000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-622188241/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1223948157/5000000000) := imul_px (-622188241/2500000000) (-1223948157/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (327282111/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (839159597/5000000000) := imul_nn (327282111/2000000000) (839159597/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (238702827/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5158336843/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35069869579/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17720709339/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2559018669/10000000000) (-2349730953/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (9305159731/2500000000) (37767261779/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6844070651/2500000000) (-13463429727/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7285337651/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2122667843/2500000000) := iadd (7285337651/10000000000) (2122667843/2500000000) (iadd (6932324051/2000000000) (17708765413/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1266710119/2500000000) (5496852699/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-8791133149/5000000000) (-17260951433/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3600103221/2000000000) (9230755567/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (154651231/400000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1269650723/2500000000) := isub (154651231/400000000) (1269650723/2500000000) (isub (22327791909/10000000000) (23079118997/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7285337651/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (154651231/400000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (129/256) (65/128) (341/320) (5011363/16777216) (7285337651/10000000000) (154651231/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1353/1280) ≤ t) (h4 : t ≤ (2717/2560)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1353/1280) ≤ t ∧ t ≤ (2717/2560) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (192067/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (192957/262144) := imul_nn (192067/262144) (192957/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (47/64) (445/262144) (by norm_num) hx2
  have hc2 : (231597217/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (743387287/1000000000) := cos_encl2 _ (47/64) (isub (231597217/312500000) (743387287/1000000000) (imul_nn (7422486559/10000000000) (1484499451/2000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-2275123/2000000000) (2275123/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6688624159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3356916897/5000000000) := sin_encl2 _ (47/64) (iadd (6688624159/10000000000) (3356916897/5000000000) (imul_nn (1675306037/2500000000) (1340246761/2000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-12599989/10000000000) (12599989/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1036799173/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5228154609/10000000000) := imul_nn (1036799173/2000000000) (5228154609/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4678623791/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1180439917/2500000000) := imul_nn (4678623791/10000000000) (1180439917/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3036799173/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15228154609/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4678623791/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1180439917/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (304391/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (305657/262144) := imul_nn (304391/262144) (305657/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2383/2048) (633/262144) (by norm_num) hx3
  have hc3 : (49230217/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (995693427/2500000000) := cos_encl2 _ (2383/2048) (isub (49230217/125000000) (995693427/2500000000) (imul_nn (12376843/31250000) (990150327/2500000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-55431/25000000) (55431/25000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2293163829/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9191809443/10000000000) := sin_encl2 _ (2383/2048) (iadd (2293163829/2500000000) (9191809443/10000000000) (imul_nn (4591109497/5000000000) (1836449153/2000000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-4781839/5000000000) (4781839/5000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (558786609/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (569951153/2500000000) := imul_nn (558786609/2500000000) (569951153/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5205702181/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5261541603/10000000000) := imul_nn (5205702181/10000000000) (5261541603/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17419142301/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17507959221/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2471081493/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9983301271/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (12003/8192) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (12053/8192) := imul_nn (12003/8192) (12053/8192) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3007/2048) (25/8192) (by norm_num) hx4
  have hc4 : (993188323/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1053907687/10000000000) := cos_encl2 _ (3007/2048) (isub (993188323/10000000000) (1053907687/10000000000) (imul_nn (1023545621/10000000000) (1023550389/10000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-15178649/5000000000) (15178649/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4972154679/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9950602937/10000000000) := sin_encl2 _ (3007/2048) (iadd (4972154679/5000000000) (9950602937/10000000000) (imul_nn (4973716493/5000000000) (9947479309/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-780907/2500000000) (780907/2500000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (121488257/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (521277691/10000000000) := imul_nn (121488257/2500000000) (521277691/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4865610217/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (615213669/1250000000) := imul_nn (4865610217/10000000000) (615213669/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (17905095329/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1126827307/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14749936189/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14905010623/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (1783667/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1791117/1048576) := imul_nn (1783667/1048576) (1791117/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3491/2048) (3725/1048576) (by norm_num) hx5
  have hc5 : (-342288491/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1298731771/10000000000) := cos_encl2 _ (3491/2048) (isub (-342288491/2500000000) (-1298731771/10000000000) (imul_py (-1333947077/10000000000) (-666969329/5000000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-35206887/10000000000) (35206887/10000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (990582861/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9915368673/10000000000) := sin_encl2 _ (3491/2048) (iadd (990582861/1000000000) (9915368673/10000000000) (imul_nn (9910567373/10000000000) (991062991/1000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-4738763/10000000000) (4738763/10000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-604653761/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-141596633/2500000000) := imul_px (-604653761/10000000000) (-141596633/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4320005131/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (875776591/2000000000) := imul_nn (4320005131/10000000000) (875776591/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (540638799/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (873142519/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (476748533/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9641946789/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (992973/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (997171/524288) := imul_nn (992973/524288) (997171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3887/2048) (2099/524288) (by norm_num) hx6
  have hc6 : (-3251394163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1587772381/5000000000) := cos_encl2 _ (3887/2048) (isub (-3251394163/10000000000) (-1587772381/5000000000) (imul_py (-160674117/500000000) (-642691317/2000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-37911823/10000000000) (37911823/10000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4728334893/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (296327381/312500000) := sin_encl2 _ (3887/2048) (iadd (4728334893/5000000000) (296327381/312500000) (imul_nn (9469535043/10000000000) (1893922187/2000000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-12865257/10000000000) (12865257/10000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1308925213/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1260619013/10000000000) := imul_px (-1308925213/10000000000) (-1260619013/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1877041363/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (30539151/80000000) := imul_nn (1877041363/5000000000) (30539151/80000000) hp6 hs6 (by norm_num)
  have hS6 : (3198303271/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16202231367/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11412012023/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23101287453/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (2156733/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2165571/1048576) := imul_nn (2156733/1048576) (2165571/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4221/2048) (4419/1048576) (by norm_num) hx7
  have hc7 : (-4745545319/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4671144907/10000000000) := cos_encl2 _ (4221/2048) (isub (-4745545319/10000000000) (-4671144907/10000000000) (imul_py (-4708366019/10000000000) (-4708324207/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-371793/100000000) (371793/100000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8802283593/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8842046747/10000000000) := sin_encl2 _ (4221/2048) (iadd (8802283593/10000000000) (8842046747/10000000000) (imul_nn (4411062999/5000000000) (4411102171/5000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-3968481/2000000000) (3968481/2000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1766586763/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-856326747/5000000000) := imul_px (-1766586763/10000000000) (-856326747/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1613658113/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (329155907/1000000000) := imul_nn (1613658113/5000000000) (329155907/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1778116199/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14489577873/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1628208767/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26392846523/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (1152403/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1157229/524288) := imul_nn (1152403/524288) (1157229/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4511/2048) (2413/524288) (by norm_num) hx8
  have hc8 : (-5943447421/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5869106957/10000000000) := cos_encl2 _ (4511/2048) (isub (-5943447421/10000000000) (-5869106957/10000000000) (imul_py (-5906308467/10000000000) (-5906245911/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-18569477/5000000000) (18569477/5000000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4021074991/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4048301109/5000000000) := sin_encl2 _ (4511/2048) (iadd (4021074991/5000000000) (4048301109/5000000000) (imul_nn (8069333367/10000000000) (8069418833/10000000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-5436677/2000000000) (5436677/2000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-82698607/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2008704593/10000000000) := imul_px (-82698607/400000000) (-2008704593/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2752429581/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (88014171/312500000) := imul_nn (2752429581/10000000000) (88014171/312500000) hp8 hs8 (by norm_num)
  have hS8 : (12157464417/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (39002729/31250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28803769853/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5841859999/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (2435129/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2445255/1048576) := imul_nn (2435129/1048576) (2445255/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2383/1024) (5063/1048576) (by norm_num) hx9
  have hc9 : (-1379569387/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6827527979/10000000000) := cos_encl2 _ (2383/1024) (isub (-1379569387/2000000000) (-6827527979/10000000000) (imul_py (-6862727457/10000000000) (-6862647457/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-17559739/5000000000) (17559739/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7240221771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (292263171/400000000) := sin_encl2 _ (2383/1024) (iadd (7240221771/10000000000) (292263171/400000000) (imul_nn (7273358129/10000000000) (7273442917/10000000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-16568179/5000000000) (16568179/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2260151161/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2199034331/10000000000) := imul_px (-2260151161/10000000000) (-2199034331/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1165978103/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (478815311/2000000000) := imul_nn (1165978103/5000000000) (478815311/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1237164157/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10281838949/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31135726059/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (632067531/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (2552133/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2562747/1048576) := imul_nn (2552133/1048576) (2562747/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4995/2048) (5307/1048576) (by norm_num) hx10
  have hc10 : (-76641731/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-237458203/312500000) := cos_encl2 _ (4995/2048) (isub (-76641731/100000000) (-237458203/312500000) (imul_py (-7631466669/10000000000) (-7631368927/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-32706431/10000000000) (32706431/10000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3211773221/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (16252193/25000000) := sin_encl2 _ (4995/2048) (iadd (3211773221/5000000000) (16252193/25000000) (imul_nn (6462170437/10000000000) (1292450641/2000000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-7724799/2000000000) (7724799/2000000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1190208329/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-57949801/250000000) := imul_px (-1190208329/5000000000) (-57949801/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1959519787/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (504777103/2500000000) := imul_nn (1959519787/10000000000) (504777103/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3758448299/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7963846909/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16547622923/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16811242481/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (2657773/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2669075/1048576) := imul_nn (2657773/1048576) (2669075/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2601/1024) (5651/1048576) (by norm_num) hx11
  have hc11 : (-8275072813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-65711643/80000000) := cos_encl2 _ (2601/1024) (isub (-8275072813/10000000000) (-65711643/80000000) (imul_py (-4122286979/5000000000) (-824445423/1000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-6099771/2000000000) (6099771/2000000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2807363151/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2851836013/5000000000) := sin_encl2 _ (2601/1024) (iadd (2807363151/5000000000) (2851836013/5000000000) (imul_nn (707394759/1250000000) (88425629/156250000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-4443177/1000000000) (4443177/1000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-122436183/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2385525281/10000000000) := imul_px (-122436183/500000000) (-2385525281/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1630648199/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1687805891/10000000000) := imul_nn (1630648199/10000000000) (1687805891/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2534086469/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1394580407/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6945178809/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35310290853/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (2753949/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2765411/1048576) := imul_nn (2753949/1048576) (2765411/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2695/1024) (5731/1048576) (by norm_num) hx12
  have hc12 : (-4377651117/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1740366469/2000000000) := cos_encl2 _ (2695/1024) (isub (-4377651117/5000000000) (-1740366469/2000000000) (imul_py (-349145299/400000000) (-1091062763/1250000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-26669759/10000000000) (26669759/10000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1207967447/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (985471097/2000000000) := sin_encl2 _ (2695/1024) (iadd (1207967447/2500000000) (985471097/2000000000) (imul_nn (975915239/2000000000) (2439824539/5000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-47706407/10000000000) (47706407/10000000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-495769273/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-604084399/2500000000) := imul_px (-495769273/2000000000) (-604084399/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (268344141/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1395058321/10000000000) := imul_nn (268344141/2000000000) (1395058321/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2589326573/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (98812001/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (144270459/40000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18352674587/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp165 rp166 h1 h2
  have hx13 : (710733/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (713651/262144) := imul_nn (710733/262144) (713651/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1391/512) (1459/262144) (by norm_num) hx13
  have hc13 : (-285442723/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-227203753/250000000) := cos_encl2 _ (1391/512) (isub (-285442723/312500000) (-227203753/250000000) (imul_py (-9111229187/10000000000) (-9111088069/10000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-22937949/10000000000) (22937949/10000000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (407057351/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (521507131/1250000000) := sin_encl2 _ (1391/512) (iadd (407057351/1000000000) (521507131/1250000000) (imul_nn (2060641681/5000000000) (1030336799/2500000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-12677463/2500000000) (12677463/2500000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-620775911/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2421576491/10000000000) := imul_px (-620775911/2500000000) (-2421576491/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1084621731/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (226832943/2000000000) := imul_nn (1084621731/10000000000) (226832943/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (106222929/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (740407541/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37152236481/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37839513889/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-364419337/10000000000) (-51451731/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39271074967/10000000000) (40160140327/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-8070086843/2500000000) (-31480494383/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3313154129/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8628194213/10000000000) := iadd (3313154129/5000000000) (8628194213/10000000000) (iadd (3890665563/1000000000) (10027172149/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22456191/2000000000) (196453837/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-18624135743/10000000000) (-3599122909/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (14100082503/10000000000) (2948828259/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (672750841/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1327467147/2500000000) := isub (672750841/2000000000) (1327467147/2500000000) (isub (36215791/20000000) (19409951091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3313154129/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (672750841/2000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (33/64) (2717/2560) (2280425/8388608) (3313154129/5000000000) (672750841/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2717/2560) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2717/2560) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (771391/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (774849/1048576) := imul_nn (771391/1048576) (774849/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (755/1024) (1729/1048576) (by norm_num) hx2
  have hc2 : (147834747/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7413918401/10000000000) := cos_encl2 _ (755/1024) (isub (147834747/200000000) (7413918401/10000000000) (imul_nn (7402822843/10000000000) (1850708227/2500000000) pt109.1 hd2.1 (by norm_num)) (imul_px (-11085493/10000000000) (11085493/10000000000) pt109.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6710734919/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3367578583/5000000000) := sin_encl2 _ (755/1024) (iadd (6710734919/10000000000) (3367578583/5000000000) (imul_nn (210091921/312500000) (6722950613/10000000000) pt109.2 hd2.1 (by norm_num)) (imul_px (-12206553/10000000000) (12206553/10000000000) pt109.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1034088847/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5214120867/10000000000) := imul_nn (1034088847/2000000000) (5214120867/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (117352251/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2368378071/5000000000) := imul_nn (117352251/250000000) (2368378071/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3034088847/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15214120867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (117352251/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2368378071/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (1222627/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1227805/1048576) := imul_nn (1222627/1048576) (1227805/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2393/2048) (2589/1048576) (by norm_num) hx3
  have hc3 : (3892988131/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (984609527/2500000000) := cos_encl2 _ (2393/2048) (isub (3892988131/10000000000) (984609527/2500000000) (imul_nn (3915707151/10000000000) (244732443/625000000) pt112.1 hd3.1 (by norm_num)) (imul_px (-1135951/500000000) (1135951/500000000) pt112.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1838355779/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4605571629/5000000000) := sin_encl2 _ (2393/2048) (iadd (1838355779/2000000000) (4605571629/5000000000) (imul_nn (2300361763/2500000000) (9201475101/10000000000) pt112.2 hd3.1 (by norm_num)) (imul_px (-9668157/10000000000) (9668157/10000000000) pt112.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2209364257/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (140901637/625000000) := imul_nn (2209364257/10000000000) (140901637/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5216555271/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2636304297/5000000000) := imul_nn (5216555271/10000000000) (2636304297/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4344952123/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17468547059/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9910645311/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (39099081/39062500) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (771213/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (771213/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3019/2048) (1651/524288) (by norm_num) hx4
  have hc4 : (233474767/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (39863617/400000000) := cos_encl2 _ (3019/2048) (isub (233474767/2500000000) (39863617/400000000) (imul_nn (965242353/10000000000) (48262357/500000000) pt115.1 hd4.1 (by norm_num)) (imul_px (-6268657/2000000000) (6268657/2000000000) pt115.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4975108467/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2489086369/2500000000) := sin_encl2 _ (3019/2048) (iadd (4975108467/5000000000) (2489086369/2500000000) (imul_nn (9953256529/10000000000) (9953305881/10000000000) pt115.2 hd4.1 (by norm_num)) (imul_px (-607919/2000000000) (607919/2000000000) pt115.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (456943633/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6161597/125000000) := imul_nn (456943633/10000000000) (6161597/125000000) hp4 hc4 (by norm_num)
  have hi4 : (4868500711/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4924549693/10000000000) := imul_nn (4868500711/10000000000) (4924549693/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (142694017/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17961474819/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7389573011/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14933914429/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (55961/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55961/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3505/2048) (119/32768) (by norm_num) hx5
  have hc5 : (-287524247/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1365697179/10000000000) := cos_encl2 _ (3505/2048) (isub (-287524247/2000000000) (-1365697179/10000000000) (imul_py (-1401663829/10000000000) (-280330917/2000000000) pt118.1 hd5.1 (by norm_num)) (imul_px (-17978703/5000000000) (17978703/5000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896124077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238296239/1250000000) := sin_encl2 _ (3505/2048) (iadd (9896124077/10000000000) (1238296239/1250000000) (imul_nn (2475303587/2500000000) (9901279641/10000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-5090271/10000000000) (5090271/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-634890677/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-595590641/10000000000) := imul_px (-634890677/10000000000) (-595590641/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (269735807/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (437490887/1000000000) := imul_nn (269735807/625000000) (437490887/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (2150232681/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8682942089/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9547459467/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19308823299/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (498389/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (500523/262144) := imul_nn (498389/262144) (500523/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1951/1024) (1067/262144) (by norm_num) hx6
  have hc6 : (-664240037/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-81106967/250000000) := cos_encl2 _ (1951/1024) (isub (-664240037/2000000000) (-81106967/250000000) (imul_py (-328275303/1000000000) (-656545167/2000000000) pt121.1 hd6.1 (by norm_num)) (imul_px (-7689431/2000000000) (7689431/2000000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4716190463/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891836527/2000000000) := sin_encl2 _ (1951/1024) (iadd (4716190463/5000000000) (1891836527/2000000000) (imul_nn (9445742657/10000000000) (1180727613/1250000000) pt121.2 hd6.1 (by norm_num)) (imul_nx (-13361731/10000000000) (13361731/10000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1337027269/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-257580963/2000000000) := imul_px (-1337027269/10000000000) (-257580963/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3744440601/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1904008253/5000000000) := imul_nn (3744440601/10000000000) (1904008253/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15864834179/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16077979363/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4567871907/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4623367961/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (2165373/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2174339/1048576) := imul_nn (2165373/1048576) (2174339/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2119/1024) (4483/1048576) (by norm_num) hx7
  have hc7 : (-4818983531/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4743841083/10000000000) := cos_encl2 _ (2119/1024) (isub (-4818983531/10000000000) (-4743841083/10000000000) (imul_py (-4781434157/10000000000) (-4781390457/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-18774687/5000000000) (18774687/5000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4381147649/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8803259909/10000000000) := sin_encl2 _ (2119/1024) (iadd (4381147649/5000000000) (8803259909/10000000000) (imul_nn (8782737469/10000000000) (4391408869/5000000000) pt124.2 hd7.1 (by norm_num)) (imul_nx (-20442171/10000000000) (20442171/10000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1793925027/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-217413401/1250000000) := imul_px (-1793925027/10000000000) (-217413401/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (200790919/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3277120199/10000000000) := imul_nn (200790919/625000000) (3277120199/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (439715911/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2867734431/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26052014239/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6598490001/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (2314151/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2323545/1048576) := imul_nn (2314151/1048576) (2323545/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4529/2048) (4697/1048576) (by norm_num) hx8
  have hc8 : (-6012914357/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5941029793/10000000000) := cos_encl2 _ (4529/2048) (isub (-6012914357/10000000000) (-5941029793/10000000000) (imul_py (-2988501029/5000000000) (-1494235523/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_px (-35912299/10000000000) (35912299/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (159806861/200000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (160879407/200000000) := sin_encl2 _ (4529/2048) (iadd (159806861/200000000) (160879407/200000000) (imul_nn (8017116483/10000000000) (8017196917/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-26773433/10000000000) (26773433/10000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2091629681/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2033320217/10000000000) := imul_px (-2091629681/10000000000) (-2033320217/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (546939727/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2798145149/10000000000) := imul_nn (546939727/2000000000) (2798145149/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11979279471/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6152675969/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14393356437/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29192105153/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (1222627/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1227805/524288) := imul_nn (1222627/524288) (1227805/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2393/1024) (2589/524288) (by norm_num) hx9
  have hc9 : (-6969013327/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6897759749/10000000000) := cos_encl2 _ (2393/1024) (isub (-6969013327/10000000000) (-6897759749/10000000000) (imul_py (-6933428807/10000000000) (-6933344269/10000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-889613/250000000) (889613/250000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1792938083/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (22625989/31250000) := sin_encl2 _ (2393/1024) (iadd (1792938083/2500000000) (22625989/31250000) (imul_nn (288239619/400000000) (7206078337/10000000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-34238143/10000000000) (34238143/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-8919803/39062500) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-555413707/2500000000) := imul_px (-8919803/39062500) (-555413707/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2309903327/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2372364863/10000000000) := imul_nn (2309903327/10000000000) (2372364863/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9695809903/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1008369711/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31096616201/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (123298711/39062500) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (2562477/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2572883/1048576) := imul_nn (2562477/1048576) (2572883/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5015/2048) (5203/1048576) (by norm_num) hx10
  have hc10 : (-3862951943/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-383121041/500000000) := cos_encl2 _ (5015/2048) (isub (-3862951943/5000000000) (-383121041/500000000) (imul_py (-3847104857/5000000000) (-480882187/625000000) pt133.1 hd10.1 (by norm_num)) (imul_px (-7923543/2500000000) (7923543/2500000000) pt133.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6349163153/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51404789/80000000) := sin_encl2 _ (5015/2048) (iadd (6349163153/10000000000) (51404789/80000000) (imul_nn (1596835393/2500000000) (3193710103/5000000000) pt133.2 hd10.1 (by norm_num)) (imul_nx (-38178419/10000000000) (38178419/10000000000) pt133.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-9373397/39062500) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-467488337/2000000000) := imul_px (-9373397/39062500) (-467488337/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1936828969/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (498931907/2500000000) := imul_nn (1936828969/10000000000) (498931907/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (7296220271/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (309850217/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3303344517/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8390049411/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (2668577/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2679775/1048576) := imul_nn (2668577/1048576) (2679775/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5223/2048) (5599/1048576) (by norm_num) hx11
  have hc11 : (-1041491757/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8272285261/10000000000) := cos_encl2 _ (5223/2048) (isub (-1041491757/1250000000) (-8272285261/10000000000) (imul_py (-2075542209/2500000000) (-8302050481/10000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-1488261/500000000) (1488261/500000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5529995221/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2809367793/5000000000) := sin_encl2 _ (5223/2048) (iadd (5529995221/10000000000) (2809367793/5000000000) (imul_nn (5574325669/10000000000) (2787202569/5000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-2770653/625000000) (2770653/625000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2465549793/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-150154103/625000000) := imul_px (-2465549793/10000000000) (-150154103/625000000) hp11 hc11 (by norm_num)
  have hi11 : (803020153/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (415667967/2500000000) := imul_nn (803020153/5000000000) (415667967/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2415335239/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5343789777/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8659871369/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4402858689/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (2765281/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2776607/1048576) := imul_nn (2765281/1048576) (2776607/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1353/512) (5663/1048576) (by norm_num) hx12
  have hc12 : (-2201597843/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8754572493/10000000000) := cos_encl2 _ (1353/512) (isub (-2201597843/2500000000) (-8754572493/10000000000) (imul_py (-8780545959/10000000000) (-4390208953/5000000000) pt139.1 hd12.1 (by norm_num)) (imul_px (-25845413/10000000000) (25845413/10000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4738114219/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2416512729/5000000000) := sin_encl2 _ (1353/512) (iadd (4738114219/10000000000) (2416512729/5000000000) (imul_nn (2392767471/5000000000) (957120947/2000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-47420723/10000000000) (47420723/10000000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-498662197/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1215491279/5000000000) := imul_px (-498662197/2000000000) (-1215491279/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (32892163/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1368351117/10000000000) := imul_nn (32892163/250000000) (1368351117/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2337359493/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2912807219/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8988792999/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36591220629/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp165 rp166 h1 h2
  have hx13 : (1427009/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1433023/524288) := imul_nn (1427009/524288) (1433023/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2793/1024) (3007/524288) (by norm_num) hx13
  have hc13 : (-4589024897/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9131749493/10000000000) := cos_encl2 _ (2793/1024) (isub (-4589024897/5000000000) (-9131749493/10000000000) (imul_py (-2288743733/2500000000) (-1830964871/2000000000) pt142.1 hd13.1 (by norm_num)) (imul_px (-11537431/5000000000) (11537431/5000000000) pt142.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1985331583/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4075744177/10000000000) := sin_encl2 _ (2793/1024) (iadd (1985331583/5000000000) (4075744177/10000000000) (imul_nn (804634117/2000000000) (2011618379/5000000000) pt142.2 hd13.1 (by norm_num)) (imul_nx (-52507419/10000000000) (52507419/10000000000) pt142.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-49900661/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2433193731/10000000000) := imul_px (-49900661/200000000) (-2433193731/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (16531253/156250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (276995567/2500000000) := imul_nn (16531253/156250000) (276995567/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-157673557/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (29975843/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9253293047/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37699202897/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14 : (1468481/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1474495/524288) := imul_nn (1468481/524288) (1474495/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1437/512) (3007/524288) (by norm_num) hx14
  have hc14 : (-9463114421/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4712625923/5000000000) := cos_encl2 _ (1437/512) (isub (-9463114421/10000000000) (-4712625923/5000000000) (imul_py (-9444260801/10000000000) (-4722052733/5000000000) pt167.1 hd14.1 (by norm_num)) (imul_px (-942681/500000000) (942681/500000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (404127249/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1670702619/5000000000) := sin_encl2 _ (1437/512) (iadd (404127249/1250000000) (1670702619/5000000000) (imul_nn (3287184581/10000000000) (3287238649/10000000000) pt167.2 hd14.1 (by norm_num)) (imul_nx (-54166589/10000000000) (54166589/10000000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1238757171/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2417244011/10000000000) := imul_px (-1238757171/5000000000) (-2417244011/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (41457743/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (874804957/10000000000) := imul_nn (41457743/500000000) (874804957/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2635187899/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1937630523/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4730290881/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19287003927/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (117317473/1250000000) (259401309/2000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (40163126011/10000000000) (513817839/125000000) hT hI14 (by norm_num)
  have e3 := icmul (-8671300197/2500000000) (-16920708077/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6416465007/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8561017511/10000000000) := iadd (6416465007/10000000000) (8561017511/10000000000) (iadd (8220333159/2000000000) (8480486733/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-561624421/2000000000) (-2056461769/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18985644491/10000000000) (-18329877163/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (290204201/250000000) (6123634699/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (163724283/500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2660507341/5000000000) := isub (163724283/500000000) (2660507341/5000000000) (isub (7760877529/5000000000) (8464591361/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6416465007/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (163724283/500000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (33/64) (341/320) (4392401/16777216) (6416465007/10000000000) (163724283/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (671/640) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  rcases le_total t (1353/1280) with g1 | g1
  · 
    rcases le_total σ (65/128) with g2 | g2
    · 
      rcases le_total t (539/512) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (539/512) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (65/128) with g5 | g5
    · 
      rcases le_total t (2717/2560) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        rcases le_total σ (129/256) with g7 | g7
        · 
          exact bx5 σ t h1 g7 g6 h4
        · 
          exact bx6 σ t g7 g5 g6 h4
    · 
      rcases le_total t (2717/2560) with g8 | g8
      · 
        exact bx7 σ t g5 h2 g1 g8
      · 
        exact bx8 σ t g5 h2 g8 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (671/640) ≤ |s.im| → |s.im| ≤ (341/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c31
end EM

#print axioms EM.RB_T110_c31.zeta_ne_zero_rect
