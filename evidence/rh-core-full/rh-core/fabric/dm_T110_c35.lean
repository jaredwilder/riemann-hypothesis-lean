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

namespace RB_T110_c35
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

theorem pt0 : ((3691552511/5000000000) ≤ Real.cos (379/512) ∧ Real.cos (379/512) ≤ (7383105023/10000000000)) ∧ ((1686152429/2500000000) ≤ Real.sin (379/512) ∧ Real.sin (379/512) ≤ (6744609717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3875245237/10000000000) ≤ Real.cos (1201/1024) ∧ Real.cos (1201/1024) ≤ (1937622619/5000000000)) ∧ ((4609296973/5000000000) ≤ Real.sin (1201/1024) ∧ Real.sin (1201/1024) ≤ (9218593947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((902047953/10000000000) ≤ Real.cos (379/256) ∧ Real.cos (379/256) ≤ (451023977/5000000000)) ∧ ((4979616187/5000000000) ≤ Real.sin (379/256) ∧ Real.sin (379/256) ≤ (79673859/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1474144723/10000000000) ≤ Real.cos (55/32) ∧ Real.cos (55/32) ≤ (-737072361/5000000000)) ∧ ((9890748067/10000000000) ≤ Real.sin (55/32) ∧ Real.sin (55/32) ≤ (2472687017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1678223787/5000000000) ≤ Real.cos (1959/1024) ∧ Real.cos (1959/1024) ≤ (-3356447573/10000000000)) ∧ ((4709943197/5000000000) ≤ Real.sin (1959/1024) ∧ Real.sin (1959/1024) ≤ (1883977279/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2427086421/5000000000) ≤ Real.cos (4255/2048) ∧ Real.cos (4255/2048) ≤ (-4854172841/10000000000)) ∧ ((4371412987/5000000000) ≤ Real.sin (4255/2048) ∧ Real.sin (4255/2048) ≤ (349713039/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6047233943/10000000000) ≤ Real.cos (4547/2048) ∧ Real.cos (4547/2048) ≤ (-3023616971/5000000000)) ∧ ((1592871139/2000000000) ≤ Real.sin (4547/2048) ∧ Real.sin (4547/2048) ≤ (497772231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6999982739/10000000000) ≤ Real.cos (4805/2048) ∧ Real.cos (4805/2048) ≤ (-3499991369/5000000000)) ∧ ((1785361337/2500000000) ≤ Real.sin (4805/2048) ∧ Real.sin (4805/2048) ≤ (7141445349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7756218987/10000000000) ≤ Real.cos (5035/2048) ∧ Real.cos (5035/2048) ≤ (-3878109493/5000000000)) ∧ ((6311978059/10000000000) ≤ Real.sin (5035/2048) ∧ Real.sin (5035/2048) ≤ (315598903/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-353257849/400000000) ≤ Real.cos (2717/1024) ∧ Real.cos (2717/1024) ≤ (-551965389/625000000)) ∧ ((4691008163/10000000000) ≤ Real.sin (2717/1024) ∧ Real.sin (2717/1024) ≤ (1172752041/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1839915899/2000000000) ≤ Real.cos (5609/2048) ∧ Real.cos (5609/2048) ≤ (-4599789747/5000000000)) ∧ ((980042637/2500000000) ≤ Real.sin (5609/2048) ∧ Real.sin (5609/2048) ≤ (3920170549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((3681656883/5000000000) ≤ Real.cos (761/1024) ∧ Real.cos (761/1024) ≤ (7363313767/10000000000)) ∧ ((6766210931/10000000000) ≤ Real.sin (761/1024) ∧ Real.sin (761/1024) ≤ (1691552733/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((1915093277/5000000000) ≤ Real.cos (603/512) ∧ Real.cos (603/512) ≤ (766037311/2000000000)) ∧ ((9237406073/10000000000) ≤ Real.sin (603/512) ∧ Real.sin (603/512) ≤ (4618703037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((33747117/400000000) ≤ Real.cos (761/512) ∧ Real.cos (761/512) ≤ (421838963/5000000000)) ∧ ((498217341/500000000) ≤ Real.sin (761/512) ∧ Real.sin (761/512) ≤ (9964346821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1541722289/10000000000) ≤ Real.cos (1767/1024) ∧ Real.cos (1767/1024) ≤ (-96357643/625000000)) ∧ ((617527493/625000000) ≤ Real.sin (1767/1024) ∧ Real.sin (1767/1024) ≤ (9880439889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-3429937257/10000000000) ≤ Real.cos (1967/1024) ∧ Real.cos (1967/1024) ≤ (-428742157/1250000000)) ∧ ((587086059/625000000) ≤ Real.sin (1967/1024) ∧ Real.sin (1967/1024) ≤ (1878675389/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-2463288531/5000000000) ≤ Real.cos (267/128) ∧ Real.cos (267/128) ≤ (-4926577061/10000000000)) ∧ ((8702231809/10000000000) ≤ Real.sin (267/128) ∧ Real.sin (267/128) ≤ (870223181/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-612086071/1000000000) ≤ Real.cos (2283/1024) ∧ Real.cos (2283/1024) ≤ (-6120860709/10000000000)) ∧ ((1976977873/2500000000) ≤ Real.sin (2283/1024) ∧ Real.sin (2283/1024) ≤ (7907911493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-7065934193/10000000000) ≤ Real.cos (603/256) ∧ Real.cos (603/256) ≤ (-441620887/625000000)) ∧ ((7076197707/10000000000) ≤ Real.sin (603/256) ∧ Real.sin (603/256) ≤ (1769049427/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-3910266267/5000000000) ≤ Real.cos (79/32) ∧ Real.cos (79/32) ≤ (-7820532533/10000000000)) ∧ ((1246423217/2000000000) ≤ Real.sin (79/32) ∧ Real.sin (79/32) ≤ (3116058043/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-2103683479/2500000000) ≤ Real.cos (5265/2048) ∧ Real.cos (5265/2048) ≤ (-1682946783/2000000000)) ∧ ((216119423/400000000) ≤ Real.sin (5265/2048) ∧ Real.sin (5265/2048) ≤ (675373197/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-8881327399/10000000000) ≤ Real.cos (341/128) ∧ Real.cos (341/128) ≤ (-4440663699/5000000000)) ∧ ((114896757/250000000) ≤ Real.sin (341/128) ∧ Real.sin (341/128) ≤ (4595870281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-9243023787/10000000000) ≤ Real.cos (11/4) ∧ Real.cos (11/4) ≤ (-4621511893/5000000000)) ∧ ((5963453/15625000) ≤ Real.sin (11/4) ∧ Real.sin (11/4) ≤ (3816609921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-951570687/1000000000) ≤ Real.cos (2897/1024) ∧ Real.cos (2897/1024) ≤ (-9515706869/10000000000)) ∧ ((3074300371/10000000000) ≤ Real.sin (2897/1024) ∧ Real.sin (2897/1024) ≤ (768575093/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-4844573129/5000000000) ≤ Real.cos (2961/1024) ∧ Real.cos (2961/1024) ≤ (-9689146257/10000000000)) ∧ ((309244159/1250000000) ≤ Real.sin (2961/1024) ∧ Real.sin (2961/1024) ≤ (2473953273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-9717471941/10000000000) ≤ Real.cos (2973/1024) ∧ Real.cos (2973/1024) ≤ (-485873597/500000000)) ∧ ((1180120659/5000000000) ≤ Real.sin (2973/1024) ∧ Real.sin (2973/1024) ≤ (2360241319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-985681937/1000000000) ≤ Real.cos (6087/2048) ∧ Real.cos (6087/2048) ≤ (-9856819369/10000000000)) ∧ ((52692281/312500000) ≤ Real.sin (6087/2048) ∧ Real.sin (6087/2048) ≤ (1686152993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (341/320) ≤ t) (h4 : t ≤ (2739/2560)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (2739/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388935/524288) := imul_nn (387257/524288) (388935/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (379/512) (839/524288) (by norm_num) hx2
  have hc2 : (7372302401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (739389819/1000000000) := cos_encl2 _ (379/512) (isub (7372302401/10000000000) (739389819/1000000000) (imul_nn (461443473/625000000) (7383105023/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-10793167/10000000000) (10793167/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732786151/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3378212323/5000000000) := sin_encl2 _ (379/512) (iadd (6732786151/10000000000) (3378212323/5000000000) (imul_nn (168615027/250000000) (6744609717/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11814929/10000000000) (11814929/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2599454113/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5228276783/10000000000) := imul_nn (2599454113/5000000000) (5228276783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4747924787/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4777514811/10000000000) := imul_nn (4747924787/10000000000) (4777514811/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7599454113/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15228276783/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4747924787/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4777514811/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1227121/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1232527/1048576) := imul_nn (1227121/1048576) (1232527/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1201/1024) (2703/1048576) (by norm_num) hx3
  have hc3 : (1925734419/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3899008761/10000000000) := cos_encl2 _ (1201/1024) (isub (1925734419/5000000000) (3899008761/10000000000) (imul_nn (3875232361/10000000000) (1937622619/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-23763523/10000000000) (23763523/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (460428689/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2307145871/2500000000) := sin_encl2 _ (1201/1024) (iadd (460428689/500000000) (2307145871/2500000000) (imul_nn (9218563317/10000000000) (9218593947/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9989537/10000000000) (9989537/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2214123697/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (450218883/2000000000) := imul_nn (2214123697/10000000000) (450218883/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5293804073/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2664063357/5000000000) := imul_nn (5293804073/10000000000) (2664063357/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17413031923/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8739685599/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (502086443/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (404225661/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1555739/1048576) := imul_nn (1549029/1048576) (1555739/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (379/256) (3355/1048576) (by norm_num) hx4
  have hc4 : (435089/5000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (933913289/10000000000) := cos_encl2 _ (379/256) (isub (435089/5000000) (933913289/10000000000) (imul_nn (180408667/2000000000) (451023977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6373067/2000000000) (6373067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295223/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2490529637/2500000000) := sin_encl2 _ (379/256) (iadd (9956295223/10000000000) (2490529637/2500000000) (imul_nn (2489795349/2500000000) (79673859/80000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2886173/10000000000) (2886173/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (432739129/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (116739189/2500000000) := imul_nn (432739129/10000000000) (116739189/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4951261153/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2490530231/5000000000) := imul_nn (4951261153/10000000000) (2490530231/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4461442763/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8973163977/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14992990013/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15086701987/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1806113/1048576) := imul_nn (1798367/1048576) (1806113/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (55/32) (3873/1048576) (by norm_num) hx5
  have hc5 : (-1510676999/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143760239/1000000000) := cos_encl2 _ (55/32) (isub (-1510676999/10000000000) (-143760239/1000000000) (imul_py (-1474144723/10000000000) (-737067333/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9133069/2500000000) (9133069/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4942617863/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9896192941/10000000000) := sin_encl2 _ (55/32) (iadd (4942617863/5000000000) (9896192941/10000000000) (imul_nn (9890680599/10000000000) (2472687017/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5444873/10000000000) (5444873/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-135119111/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-319442929/5000000000) := imul_px (-135119111/2000000000) (-319442929/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4393104347/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (276607109/625000000) := imul_nn (4393104347/10000000000) (276607109/625000000) hp5 hs5 (by norm_num)
  have hS5 : (17170175497/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1081715131/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (484652359/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19512415731/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2001867/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2010165/1048576) := imul_nn (2001867/1048576) (2010165/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1959/1024) (4149/1048576) (by norm_num) hx6
  have hc6 : (-3393720131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3319148741/10000000000) := cos_encl2 _ (1959/1024) (isub (-3393720131/10000000000) (-3319148741/10000000000) (imul_py (-1678223787/5000000000) (-1678210649/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37272557/10000000000) (37272557/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9406531879/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (943316717/1000000000) := sin_encl2 _ (1959/1024) (iadd (9406531879/10000000000) (943316717/1000000000) (imul_nn (4709906327/5000000000) (1883977279/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-531231/400000000) (531231/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1385480897/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-672792699/5000000000) := imul_px (-1385480897/10000000000) (-672792699/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3813415107/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (962768909/2500000000) := imul_nn (3813415107/10000000000) (962768909/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (78923473/50000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7980928349/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23199509467/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23363491367/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1087007/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1091553/524288) := imul_nn (1087007/524288) (1091553/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4255/2048) (2273/524288) (by norm_num) hx7
  have hc7 : (-122301913/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602027943/1250000000) := cos_encl2 _ (4255/2048) (isub (-122301913/250000000) (-602027943/1250000000) (imul_py (-2427086421/5000000000) (-2427063611/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18951839/5000000000) (18951839/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2180424753/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8763870773/10000000000) := sin_encl2 _ (4255/2048) (iadd (2180424753/2500000000) (8763870773/10000000000) (imul_nn (874274381/1000000000) (349713039/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10522399/5000000000) (10522399/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1849031823/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-225822019/1250000000) := imul_px (-1849031823/10000000000) (-225822019/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1635764339/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (66248661/200000000) := imul_nn (1635764339/5000000000) (66248661/200000000) hp7 hs7 (by norm_num)
  have hS7 : (13935662777/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7077640273/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5294207629/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26675924417/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1161607/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1166457/524288) := imul_nn (1161607/524288) (1166457/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4547/2048) (2425/524288) (by norm_num) hx8
  have hc8 : (-6084071641/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6010331557/10000000000) := cos_encl2 _ (4547/2048) (isub (-6084071641/10000000000) (-6010331557/10000000000) (imul_py (-6047233943/10000000000) (-1209433851/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18418849/5000000000) (18418849/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3968150053/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7992326091/10000000000) := sin_encl2 _ (4547/2048) (iadd (3968150053/5000000000) (7992326091/10000000000) (imul_nn (7964270501/10000000000) (497772231/625000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5594079/2000000000) (5594079/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-537761257/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2107781487/10000000000) := imul_px (-537761257/2500000000) (-2107781487/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1391602633/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2825715131/10000000000) := imul_nn (1391602633/5000000000) (2825715131/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11784617749/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12047499059/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29254243411/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7375409887/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1232583/524288) := imul_nn (1227577/524288) (1232583/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4805/2048) (2503/524288) (by norm_num) hx9
  have hc9 : (-1758519167/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965809037/10000000000) := cos_encl2 _ (4805/2048) (isub (-1758519167/2500000000) (-6965809037/10000000000) (imul_py (-6999982739/10000000000) (-3499951483/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34093929/10000000000) (34093929/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7107945391/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587431961/5000000000) := sin_encl2 _ (4805/2048) (iadd (7107945391/10000000000) (3587431961/5000000000) (imul_nn (1785340991/2500000000) (7141445349/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33418573/10000000000) (33418573/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2344693341/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2302091567/10000000000) := imul_px (-2344693341/10000000000) (-2302091567/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1174532711/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (149476403/625000000) := imul_nn (1174532711/5000000000) (149476403/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1179990551/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2436351873/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31603308833/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7973315499/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1286291/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1291629/524288) := imul_nn (1286291/524288) (1291629/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5035/2048) (2669/524288) (by norm_num) hx10
  have hc10 : (-7788351459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7723986011/10000000000) := cos_encl2 _ (5035/2048) (isub (-7788351459/10000000000) (-7723986011/10000000000) (imul_py (-7756218987/10000000000) (-7756118483/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4016559/1250000000) (4016559/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6272411581/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6351462749/10000000000) := sin_encl2 _ (5035/2048) (iadd (6272411581/10000000000) (6351462749/10000000000) (imul_nn (631189627/1000000000) (315598903/500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39484689/10000000000) (39484689/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2462894127/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2420667063/10000000000) := imul_px (-2462894127/10000000000) (-2420667063/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1965749303/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2008509809/10000000000) := imul_nn (1965749303/10000000000) (2008509809/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6977030281/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7324740429/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4196132267/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6780354361/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2679381/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2690475/1048576) := imul_nn (2679381/1048576) (2690475/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1311/512) (5547/1048576) (by norm_num) hx11
  have hc11 : (-2096981927/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8329736951/10000000000) := cos_encl2 _ (1311/512) (isub (-2096981927/2500000000) (-8329736951/10000000000) (imul_py (-835889081/1000000000) (-8358773849/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14518449/5000000000) (14518449/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1361172079/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5533202713/10000000000) := sin_encl2 _ (1311/512) (iadd (1361172079/2500000000) (5533202713/10000000000) (imul_nn (686113389/1250000000) (5488983917/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11054699/2500000000) (11054699/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-505811277/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-497618841/2000000000) := imul_px (-505811277/2000000000) (-497618841/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (813164781/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (333664813/2000000000) := imul_nn (813164781/5000000000) (333664813/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (555996737/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (302290389/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17597693849/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3557009587/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1388303/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1393905/524288) := imul_nn (1388303/524288) (1393905/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2717/1024) (2801/524288) (by norm_num) hx12
  have hc12 : (-8856507859/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1761251711/2000000000) := cos_encl2 _ (2717/1024) (isub (-8856507859/10000000000) (-1761251711/2000000000) (imul_py (-353257849/400000000) (-8831320189/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-12530817/5000000000) (12530817/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4643759361/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (236909501/500000000) := sin_encl2 _ (2717/1024) (iadd (4643759361/10000000000) (236909501/500000000) (imul_nn (4690941217/10000000000) (1172752041/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1474433/312500000) (1474433/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2556655137/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2517590141/10000000000) := imul_px (-2556655137/10000000000) (-2517590141/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (265517591/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (273559693/2000000000) := imul_nn (265517591/2000000000) (273559693/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1891318759/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2319056083/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36522975653/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7387578867/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2866013/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2877603/1048576) := imul_nn (2866013/1048576) (2877603/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5609/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-1844248897/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4588887007/5000000000) := cos_encl2 _ (5609/2048) (isub (-1844248897/2000000000) (-4588887007/5000000000) (imul_py (-1839915899/2000000000) (-2299859751/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2166499/1000000000) (2166499/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (967317203/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1985506209/5000000000) := sin_encl2 _ (5609/2048) (iadd (967317203/2500000000) (1985506209/5000000000) (imul_nn (3920110681/10000000000) (3920170549/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-50841869/10000000000) (50841869/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-511502887/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2520078609/10000000000) := imul_px (-511502887/2000000000) (-2520078609/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1062442979/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (44054451/400000000) := imul_nn (1062442979/10000000000) (44054451/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-166548919/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-100511263/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4698177329/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3803925561/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (49863009/5000000000) (166548919/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (40051961729/10000000000) (20349515843/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6649537531/2000000000) (-32761021917/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1726000023/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8271107607/10000000000) := iadd (1726000023/2500000000) (8271107607/10000000000) (iadd (40151687747/10000000000) (10258032381/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-712777327/10000000000) (-214214629/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3803925561/2000000000) (-9322945637/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (13811758727/10000000000) (572707863/400000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (903854343/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (4993654449/10000000000) := isub (903854343/2500000000) (4993654449/10000000000) (isub (17933113947/10000000000) (2350676647/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1726000023/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (903854343/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (129/256) (2739/2560) (4653165/16777216) (1726000023/2500000000) (903854343/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (341/320) ≤ t) (h4 : t ≤ (2739/2560)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (2739/2560) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388935/524288) := imul_nn (387257/524288) (388935/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (379/512) (839/524288) (by norm_num) hx2
  have hc2 : (7372302401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (739389819/1000000000) := cos_encl2 _ (379/512) (isub (7372302401/10000000000) (739389819/1000000000) (imul_nn (461443473/625000000) (7383105023/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-10793167/10000000000) (10793167/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732786151/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3378212323/5000000000) := sin_encl2 _ (379/512) (iadd (6732786151/10000000000) (3378212323/5000000000) (imul_nn (168615027/250000000) (6744609717/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11814929/10000000000) (11814929/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (518485063/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2607069833/5000000000) := imul_nn (518485063/1000000000) (2607069833/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1183771657/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2382298271/5000000000) := imul_nn (1183771657/2500000000) (2382298271/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1518485063/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7607069833/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1183771657/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2382298271/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1227121/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1232527/1048576) := imul_nn (1227121/1048576) (1232527/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1201/1024) (2703/1048576) (by norm_num) hx3
  have hc3 : (1925734419/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3899008761/10000000000) := cos_encl2 _ (1201/1024) (isub (1925734419/5000000000) (3899008761/10000000000) (imul_nn (3875232361/10000000000) (1937622619/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-23763523/10000000000) (23763523/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (460428689/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2307145871/2500000000) := sin_encl2 _ (1201/1024) (iadd (460428689/500000000) (2307145871/2500000000) (imul_nn (9218563317/10000000000) (9218593947/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9989537/10000000000) (9989537/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (440928483/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2241454503/10000000000) := imul_nn (440928483/2000000000) (2241454503/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2635567519/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2652654979/5000000000) := imul_nn (2635567519/5000000000) (2652654979/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3477898609/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17455594169/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5003110833/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (20139813/20000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1555739/1048576) := imul_nn (1549029/1048576) (1555739/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (379/256) (3355/1048576) (by norm_num) hx4
  have hc4 : (435089/5000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (933913289/10000000000) := cos_encl2 _ (379/256) (isub (435089/5000000) (933913289/10000000000) (imul_nn (180408667/2000000000) (451023977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6373067/2000000000) (6373067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295223/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2490529637/2500000000) := sin_encl2 _ (379/256) (iadd (9956295223/10000000000) (2490529637/2500000000) (imul_nn (2489795349/2500000000) (79673859/80000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2886173/10000000000) (2886173/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (430402121/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (464434939/10000000000) := imul_nn (430402121/10000000000) (464434939/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4924521869/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (247708003/500000000) := imul_nn (4924521869/10000000000) (247708003/500000000) hp4 hs4 (by norm_num)
  have hS4 : (8909947583/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4480007277/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2986148707/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2934388/1953125) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1806113/1048576) := imul_nn (1798367/1048576) (1806113/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (55/32) (3873/1048576) (by norm_num) hx5
  have hc5 : (-1510676999/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143760239/1000000000) := cos_encl2 _ (55/32) (isub (-1510676999/10000000000) (-143760239/1000000000) (imul_py (-1474144723/10000000000) (-737067333/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9133069/2500000000) (9133069/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4942617863/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9896192941/10000000000) := sin_encl2 _ (55/32) (iadd (4942617863/5000000000) (9896192941/10000000000) (imul_nn (9890680599/10000000000) (2472687017/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5444873/10000000000) (5444873/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-335680723/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-25395277/400000000) := imul_px (-335680723/5000000000) (-25395277/400000000) hp5 hc5 (by norm_num)
  have hi5 : (109139313/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4397976801/10000000000) := imul_nn (109139313/250000000) (4397976801/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (428713343/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17285147183/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3859263211/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19422043361/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (2001867/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2010165/1048576) := imul_nn (2001867/1048576) (2010165/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1959/1024) (4149/1048576) (by norm_num) hx6
  have hc6 : (-3393720131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3319148741/10000000000) := cos_encl2 _ (1959/1024) (isub (-3393720131/10000000000) (-3319148741/10000000000) (imul_py (-1678223787/5000000000) (-1678210649/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37272557/10000000000) (37272557/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9406531879/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (943316717/1000000000) := sin_encl2 _ (1959/1024) (iadd (9406531879/10000000000) (943316717/1000000000) (imul_nn (4709906327/5000000000) (1883977279/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-531231/400000000) (531231/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1375817709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-668100211/5000000000) := imul_px (-1375817709/10000000000) (-668100211/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3786817901/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1912107943/5000000000) := imul_nn (3786817901/10000000000) (1912107943/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15772716011/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15948946761/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5770783489/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23246259247/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (1087007/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1091553/524288) := imul_nn (1087007/524288) (1091553/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4255/2048) (2273/524288) (by norm_num) hx7
  have hc7 : (-122301913/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602027943/1250000000) := cos_encl2 _ (4255/2048) (isub (-122301913/250000000) (-602027943/1250000000) (imul_py (-2427086421/5000000000) (-2427063611/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18951839/5000000000) (18951839/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2180424753/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8763870773/10000000000) := sin_encl2 _ (4255/2048) (iadd (2180424753/2500000000) (8763870773/10000000000) (imul_nn (874274381/1000000000) (349713039/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10522399/5000000000) (10522399/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1835030231/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-224112019/1250000000) := imul_px (-1835030231/10000000000) (-224112019/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3246755567/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (821837503/2500000000) := imul_nn (3246755567/10000000000) (821837503/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (696884289/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14156050609/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26329889523/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26533609259/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (1161607/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1166457/524288) := imul_nn (1161607/524288) (1166457/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4547/2048) (2425/524288) (by norm_num) hx8
  have hc8 : (-6084071641/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6010331557/10000000000) := cos_encl2 _ (4547/2048) (isub (-6084071641/10000000000) (-6010331557/10000000000) (imul_py (-6047233943/10000000000) (-1209433851/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18418849/5000000000) (18418849/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3968150053/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7992326091/10000000000) := sin_encl2 _ (4547/2048) (iadd (3968150053/5000000000) (7992326091/10000000000) (imul_nn (7964270501/10000000000) (497772231/625000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5594079/2000000000) (5594079/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-533410859/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1045364723/5000000000) := imul_px (-533410859/2500000000) (-1045364723/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1380344509/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (700713893/2500000000) := imul_nn (1380344509/5000000000) (700713893/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1475505293/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12065321163/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29090578541/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29336464831/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1232583/524288) := imul_nn (1227577/524288) (1232583/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4805/2048) (2503/524288) (by norm_num) hx9
  have hc9 : (-1758519167/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965809037/10000000000) := cos_encl2 _ (4805/2048) (isub (-1758519167/2500000000) (-6965809037/10000000000) (imul_py (-6999982739/10000000000) (-3499951483/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34093929/10000000000) (34093929/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7107945391/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587431961/5000000000) := sin_encl2 _ (4805/2048) (iadd (7107945391/10000000000) (3587431961/5000000000) (imul_nn (1785340991/2500000000) (7141445349/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33418573/10000000000) (33418573/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-464931011/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-570604393/2500000000) := imul_px (-464931011/2000000000) (-570604393/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1164494991/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (474236619/2000000000) := imul_nn (1164494991/5000000000) (474236619/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9479387289/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9782903591/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31419568523/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15853823963/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (1286291/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1291629/524288) := imul_nn (1286291/524288) (1291629/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5035/2048) (2669/524288) (by norm_num) hx10
  have hc10 : (-7788351459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7723986011/10000000000) := cos_encl2 _ (5035/2048) (isub (-7788351459/10000000000) (-7723986011/10000000000) (imul_py (-7756218987/10000000000) (-7756118483/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4016559/1250000000) (4016559/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6272411581/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6351462749/10000000000) := sin_encl2 _ (5035/2048) (iadd (6272411581/10000000000) (6351462749/10000000000) (imul_nn (631189627/1000000000) (315598903/500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39484689/10000000000) (39484689/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-488168253/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-299873957/1250000000) := imul_px (-488168253/2000000000) (-299873957/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1948147371/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (497631381/2500000000) := imul_nn (1948147371/10000000000) (497631381/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (879818253/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1476782387/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16683857947/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (673963469/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (2679381/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2690475/1048576) := imul_nn (2679381/1048576) (2690475/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1311/512) (5547/1048576) (by norm_num) hx11
  have hc11 : (-2096981927/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8329736951/10000000000) := cos_encl2 _ (1311/512) (isub (-2096981927/2500000000) (-8329736951/10000000000) (imul_py (-835889081/1000000000) (-8358773849/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14518449/5000000000) (14518449/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1361172079/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5533202713/10000000000) := sin_encl2 _ (1311/512) (iadd (1361172079/2500000000) (5533202713/10000000000) (imul_nn (686113389/1250000000) (5488983917/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11054699/2500000000) (11054699/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2505478297/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-19257009/78125000) := imul_px (-2505478297/10000000000) (-19257009/78125000) hp11 hc11 (by norm_num)
  have hi11 : (1611166931/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1652770481/10000000000) := imul_nn (1611166931/10000000000) (1652770481/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4533067727/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4919014783/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1399155313/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35350943931/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp56 rp57 h1 h2
  have hx12 : (1388303/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1393905/524288) := imul_nn (1388303/524288) (1393905/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2717/1024) (2801/524288) (by norm_num) hx12
  have hc12 : (-8856507859/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1761251711/2000000000) := cos_encl2 _ (2717/1024) (isub (-8856507859/10000000000) (-1761251711/2000000000) (imul_py (-353257849/400000000) (-8831320189/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-12530817/5000000000) (12530817/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4643759361/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (236909501/500000000) := sin_encl2 _ (2717/1024) (iadd (4643759361/10000000000) (236909501/500000000) (imul_nn (4690941217/10000000000) (1172752041/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1474433/312500000) (1474433/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2531958377/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-623317689/2500000000) := imul_px (-2531958377/10000000000) (-623317689/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (657381869/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (270917163/2000000000) := imul_nn (657381869/5000000000) (270917163/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (40022187/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2425744027/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36293646563/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18352764873/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1203396451/10000000000) (-61557563/625000000) hM hS12 (by norm_num)
  have e2 := imul_nn (19337708559/5000000000) (39272049209/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7595875131/2500000000) (-1869953067/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7088520143/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8367879129/10000000000) := iadd (7088520143/10000000000) (8367879129/10000000000) (iadd (37472020667/10000000000) (38287128201/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2132432151/10000000000) (1297678299/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9104691949/5000000000) (-17863279167/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1972145607/1250000000) (812751489/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1870340769/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (125689391/250000000) := isub (1870340769/5000000000) (125689391/250000000) (isub (9997855659/5000000000) (1300296281/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7088520143/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1870340769/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (129/256) (65/128) (2739/2560) (149887/524288) (7088520143/10000000000) (1870340769/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (2739/2560) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2739/2560) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (777637/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780891/1048576) := imul_nn (777637/1048576) (780891/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (761/1024) (1627/1048576) (by norm_num) hx2
  have hc2 : (3676403129/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7373812411/10000000000) := cos_encl2 _ (761/1024) (isub (3676403129/5000000000) (7373812411/10000000000) (imul_nn (3681652451/5000000000) (7363313767/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-2624661/2500000000) (2624661/2500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6754777661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6777636057/10000000000) := sin_encl2 _ (761/1024) (iadd (6754777661/10000000000) (6777636057/10000000000) (imul_nn (3383101393/5000000000) (1691552733/2500000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-91401/80000000) (91401/80000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (103703193/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5214073989/10000000000) := imul_nn (103703193/200000000) (5214073989/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2381716541/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4792513547/10000000000) := imul_nn (2381716541/5000000000) (4792513547/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (303703193/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15214073989/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2381716541/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4792513547/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1232411/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1232411/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (603/512) (2533/1048576) (by norm_num) hx3
  have hc3 : (951965243/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3852500961/10000000000) := cos_encl2 _ (603/512) (isub (951965243/2500000000) (3852500961/10000000000) (imul_nn (1915087689/5000000000) (766037311/2000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-11157203/5000000000) (11157203/5000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9228126703/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2311664623/2500000000) := sin_encl2 _ (603/512) (iadd (9228126703/10000000000) (2311664623/2500000000) (imul_nn (9237379121/10000000000) (4618703037/5000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-4626209/5000000000) (4626209/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (437810901/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (556060779/2500000000) := imul_nn (437810901/2000000000) (556060779/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5305044613/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (667320291/1250000000) := imul_nn (5305044613/10000000000) (667320291/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3474842831/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3487663421/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2013695539/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (81048607/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1555275/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561781/1048576) := imul_nn (1555275/1048576) (1561781/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (761/512) (3253/1048576) (by norm_num) hx4
  have hc4 : (406380723/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174918069/2000000000) := cos_encl2 _ (761/512) (isub (406380723/5000000000) (174918069/2000000000) (imul_nn (168734773/2000000000) (421838963/5000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-30912419/10000000000) (30912419/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (398467261/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4983482083/5000000000) := sin_encl2 _ (761/512) (iadd (398467261/400000000) (4983482083/5000000000) (imul_nn (996429887/1000000000) (9964346821/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-523469/2000000000) (523469/2000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (202092951/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (437295277/10000000000) := imul_nn (202092951/5000000000) (437295277/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4953939759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (622935409/1250000000) := imul_nn (4953939759/10000000000) (622935409/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (17778400057/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8937806191/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7511208727/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15114559147/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1805619/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813197/1048576) := imul_nn (1805619/1048576) (1813197/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1767/1024) (3789/1048576) (by norm_num) hx5
  have hc5 : (-788712491/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1506009529/10000000000) := cos_encl2 _ (1767/1024) (isub (-788712491/5000000000) (-1506009529/10000000000) (imul_py (-1541722289/10000000000) (-770856111/5000000000) pt61.1 hd5.1 (by norm_num)) (imul_px (-35702693/10000000000) (35702693/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9874804411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (494300543/500000000) := sin_encl2 _ (1767/1024) (iadd (9874804411/10000000000) (494300543/500000000) (imul_nn (4940187691/5000000000) (9880439889/10000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-5570971/10000000000) (5570971/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-176361543/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-669286721/10000000000) := imul_px (-176361543/2500000000) (-669286721/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (54855857/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4421160177/10000000000) := imul_nn (54855857/125000000) (4421160177/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3414590777/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17206325661/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9705443007/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4883929831/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (502541/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (504563/262144) := imul_nn (502541/262144) (504563/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1967/1024) (1011/262144) (by norm_num) hx6
  have hc6 : (-3466164309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-678736939/2000000000) := cos_encl2 _ (1967/1024) (isub (-3466164309/10000000000) (-678736939/2000000000) (imul_py (-3429937257/10000000000) (-3429911747/10000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-9056763/2500000000) (9056763/2500000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9380078987/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2351651261/2500000000) := sin_encl2 _ (1967/1024) (iadd (9380078987/10000000000) (2351651261/2500000000) (imul_nn (4696653543/5000000000) (1878675389/2000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-13228099/10000000000) (13228099/10000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1415056119/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-137580233/1000000000) := imul_px (-1415056119/10000000000) (-137580233/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (950672771/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (384023169/1000000000) := imul_nn (950672771/2500000000) (384023169/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (7828948883/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15830523331/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11606788549/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11687975507/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1091327/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095937/524288) := imul_nn (1091327/524288) (1095937/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (267/128) (2305/524288) (by norm_num) hx7
  have hc7 : (-496483589/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-244413531/500000000) := cos_encl2 _ (267/128) (isub (-496483589/1000000000) (-244413531/500000000) (imul_py (-2463288531/5000000000) (-615816181/1250000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9564707/2500000000) (9564707/2500000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8680488313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2180972801/2500000000) := sin_encl2 _ (267/128) (iadd (8680488313/10000000000) (2180972801/2500000000) (imul_nn (8702147707/10000000000) (870223181/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-10829697/5000000000) (10829697/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-187653229/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1833601171/10000000000) := imul_px (-187653229/1000000000) (-1833601171/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3256070453/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (824330547/2500000000) := imul_nn (3256070453/10000000000) (824330547/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3445341369/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (174961527/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26469647551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13336636601/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2332913/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342671/1048576) := imul_nn (2332913/1048576) (2342671/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2283/1024) (4879/1048576) (by norm_num) hx8
  have hc8 : (-6157656041/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6083999119/10000000000) := cos_encl2 _ (2283/1024) (isub (-6157656041/10000000000) (-6083999119/10000000000) (imul_py (-612086071/1000000000) (-122415889/200000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36795331/10000000000) (36795331/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7879345663/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3968195859/5000000000) := sin_encl2 _ (2283/1024) (iadd (7879345663/10000000000) (3968195859/5000000000) (imul_nn (247119559/312500000) (7907911493/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-1139209/400000000) (1139209/400000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-544265263/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2133616189/10000000000) := imul_px (-544265263/2500000000) (-2133616189/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2763231739/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (350742417/1250000000) := imul_nn (2763231739/10000000000) (350742417/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1450538053/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11863305971/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2923287929/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14739606269/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1232411/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237477/524288) := imul_nn (1232411/524288) (1237477/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (603/256) (2533/524288) (by norm_num) hx9
  have hc9 : (-7100121527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-878958049/1250000000) := cos_encl2 _ (603/256) (isub (-7100121527/10000000000) (-878958049/1250000000) (imul_py (-7065934193/10000000000) (-3532925863/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-17093667/5000000000) (17093667/5000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3520988687/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (222197983/312500000) := sin_encl2 _ (603/256) (iadd (3520988687/5000000000) (222197983/312500000) (imul_nn (3538057561/5000000000) (1769049427/2500000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-8534437/2500000000) (8534437/2500000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-473341661/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1161927869/5000000000) := imul_px (-473341661/2000000000) (-1161927869/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1163632009/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2370112949/10000000000) := imul_nn (1163632009/5000000000) (2370112949/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9237596119/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9539450233/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7890035827/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31849325487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2583257/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2594087/1048576) := imul_nn (2583257/1048576) (2594087/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (79/32) (5415/1048576) (by norm_num) hx10
  have hc10 : (-3926358047/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1947061173/2500000000) := cos_encl2 _ (79/32) (isub (-3926358047/5000000000) (-1947061173/2500000000) (imul_py (-3910266267/5000000000) (-1955107063/2500000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-804589/250000000) (804589/250000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (386977913/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3136251231/5000000000) := sin_encl2 _ (79/32) (iadd (386977913/625000000) (3136251231/5000000000) (imul_nn (779004123/1250000000) (3116058043/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-5048297/1250000000) (5048297/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1241624011/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1220402741/5000000000) := imul_px (-1241624011/5000000000) (-1220402741/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (485109469/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1983540363/10000000000) := imul_nn (485109469/2500000000) (1983540363/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6754348097/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7098644751/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (523446581/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (676657317/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2690185/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2701175/1048576) := imul_nn (2690185/1048576) (2701175/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5265/2048) (5495/1048576) (by norm_num) hx11
  have hc11 : (-422152397/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8386304347/10000000000) := cos_encl2 _ (5265/2048) (isub (-422152397/500000000) (-8386304347/10000000000) (imul_py (-2103683479/2500000000) (-8414618371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-3539253/1250000000) (3539253/1250000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2679407237/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (680885311/1250000000) := sin_encl2 _ (5265/2048) (iadd (2679407237/5000000000) (680885311/1250000000) (imul_nn (2701455693/5000000000) (675373197/1250000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-2756057/625000000) (2756057/625000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2545675767/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1252495449/5000000000) := imul_px (-2545675767/10000000000) (-1252495449/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1600679027/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (164235783/1000000000) := imul_nn (1600679027/10000000000) (164235783/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (420867233/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4593653853/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35101260211/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (55430037/15625000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1393901/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1399571/524288) := imul_nn (1393901/524288) (1399571/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (341/128) (2835/524288) (by norm_num) hx12
  have hc12 : (-4453089401/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8856346153/10000000000) := cos_encl2 _ (341/128) (isub (-4453089401/5000000000) (-8856346153/10000000000) (imul_py (-8881327399/10000000000) (-2220299389/2500000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-24851403/10000000000) (24851403/10000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4547778791/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (232194729/500000000) := sin_encl2 _ (341/128) (iadd (4547778791/10000000000) (232194729/500000000) (imul_nn (459580309/1000000000) (4595870281/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-48024299/10000000000) (48024299/10000000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2570993911/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2531909507/10000000000) := imul_px (-2570993911/10000000000) (-2531909507/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (162518551/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (13405777/100000000) := imul_nn (162518551/1250000000) (13405777/100000000) hp12 hs12 (by norm_num)
  have hS12 : (1637678419/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1030872173/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36401408619/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1840790069/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1438801/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1444783/524288) := imul_nn (1438801/524288) (1444783/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (11/4) (2991/524288) (by norm_num) hx13
  have hc13 : (-289524909/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4610550037/5000000000) := cos_encl2 _ (11/4) (isub (-289524909/312500000) (-4610550037/5000000000) (imul_py (-9243023787/10000000000) (-73942987/80000000) pt69.1 hd13.1 (by norm_num)) (imul_px (-21773301/10000000000) (21773301/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3675603/9765625) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3869340261/10000000000) := sin_encl2 _ (11/4) (iadd (3675603/9765625) (3869340261/10000000000) (imul_nn (954136953/2500000000) (3816609921/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-2636517/500000000) (2636517/500000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-16059961/62500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2531975293/10000000000) := imul_px (-16059961/62500000) (-2531975293/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (258371907/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1073162477/10000000000) := imul_nn (258371907/2500000000) (1073162477/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-931915341/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-470230947/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37434896247/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37888963857/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp71 rp72 h1 h2
  have hx14 : (2960421/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2972635/1048576) := imul_nn (2960421/1048576) (2972635/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2897/1024) (6107/1048576) (by norm_num) hx14
  have hc14 : (-953361187/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4748820241/5000000000) := cos_encl2 _ (2897/1024) (isub (-953361187/1000000000) (-4748820241/5000000000) (imul_py (-951570687/1000000000) (-4757772741/5000000000) pt70.1 hd14.1 (by norm_num)) (imul_px (-3581/2000000) (3581/2000000) pt70.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (603765581/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3129720697/10000000000) := sin_encl2 _ (2897/1024) (iadd (603765581/2000000000) (3129720697/10000000000) (imul_nn (307424823/1000000000) (768575093/2500000000) pt70.2 hd14.1 (by norm_num)) (imul_nx (-2216813/400000000) (2216813/400000000) pt70.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1273983161/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-628079223/2500000000) := imul_px (-1273983161/5000000000) (-628079223/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (159708137/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (209113373/2500000000) := imul_nn (159708137/2000000000) (209113373/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3479881663/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2982547839/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9558359233/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38725417349/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (739811671/5000000000) (54373151/312500000) hM hS14 (by norm_num)
  have e2 := imul_nn (40906790529/10000000000) (20799784709/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8917882127/2500000000) (-4396554561/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6714885363/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4083536881/5000000000) := iadd (6714885363/10000000000) (4083536881/5000000000) (iadd (42386413871/10000000000) (173358041/40000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3738154131/10000000000) (-398886647/1250000000) hT hS14 (by norm_num)
  have f2 := imul_py (-774508347/400000000) (-9483684551/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (1117956959/1000000000) (1463793611/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3518866083/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (4992045909/10000000000) := isub (3518866083/10000000000) (4992045909/10000000000) (isub (15229214971/10000000000) (16171615499/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6714885363/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3518866083/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (129/256) (275/256) (2241951/8388608) (6714885363/10000000000) (3518866083/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2739/2560) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2739/2560) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (777637/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780891/1048576) := imul_nn (777637/1048576) (780891/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (761/1024) (1627/1048576) (by norm_num) hx2
  have hc2 : (3676403129/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7373812411/10000000000) := cos_encl2 _ (761/1024) (isub (3676403129/5000000000) (7373812411/10000000000) (imul_nn (3681652451/5000000000) (7363313767/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-2624661/2500000000) (2624661/2500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6754777661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6777636057/10000000000) := sin_encl2 _ (761/1024) (iadd (6754777661/10000000000) (6777636057/10000000000) (imul_nn (3383101393/5000000000) (1691552733/2500000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-91401/80000000) (91401/80000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (517113923/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1299993819/2500000000) := imul_nn (517113923/1000000000) (1299993819/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (475055299/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2389777361/5000000000) := imul_nn (475055299/1000000000) (2389777361/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1517113923/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3799993819/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (475055299/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2389777361/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1232411/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1232411/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (603/512) (2533/1048576) (by norm_num) hx3
  have hc3 : (951965243/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3852500961/10000000000) := cos_encl2 _ (603/512) (isub (951965243/2500000000) (3852500961/10000000000) (imul_nn (1915087689/5000000000) (766037311/2000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-11157203/5000000000) (11157203/5000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9228126703/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2311664623/2500000000) := sin_encl2 _ (603/512) (iadd (9228126703/10000000000) (2311664623/2500000000) (imul_nn (9237379121/10000000000) (4618703037/5000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-4626209/5000000000) (4626209/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1089840287/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (221471819/1000000000) := imul_nn (1089840287/5000000000) (221471819/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1320581861/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5315700883/10000000000) := imul_nn (1320581861/2500000000) (5315700883/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4337704951/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8707346733/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5016440217/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2019051121/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1555275/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561781/1048576) := imul_nn (1555275/1048576) (1561781/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (761/512) (3253/1048576) (by norm_num) hx4
  have hc4 : (406380723/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174918069/2000000000) := cos_encl2 _ (761/512) (isub (406380723/5000000000) (174918069/2000000000) (imul_nn (168734773/2000000000) (421838963/5000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-30912419/10000000000) (30912419/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (398467261/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4983482083/5000000000) := sin_encl2 _ (761/512) (iadd (398467261/400000000) (4983482083/5000000000) (imul_nn (996429887/1000000000) (9964346821/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-523469/2000000000) (523469/2000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (402003097/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27183353/625000000) := imul_nn (402003097/10000000000) (27183353/625000000) hp4 hc4 (by norm_num)
  have hi4 : (615898251/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (991313957/2000000000) := imul_nn (615898251/1250000000) (991313957/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17752822901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8924813557/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7480033221/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1505182539/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (1805619/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813197/1048576) := imul_nn (1805619/1048576) (1813197/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1767/1024) (3789/1048576) (by norm_num) hx5
  have hc5 : (-788712491/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1506009529/10000000000) := cos_encl2 _ (1767/1024) (isub (-788712491/5000000000) (-1506009529/10000000000) (imul_py (-1541722289/10000000000) (-770856111/5000000000) pt61.1 hd5.1 (by norm_num)) (imul_px (-35702693/10000000000) (35702693/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9874804411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (494300543/500000000) := sin_encl2 _ (1767/1024) (iadd (9874804411/10000000000) (494300543/500000000) (imul_nn (4940187691/5000000000) (9880439889/10000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-5570971/10000000000) (5570971/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-350512491/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-83136533/1250000000) := imul_px (-350512491/5000000000) (-83136533/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (872193157/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4393451773/10000000000) := imul_nn (872193157/2000000000) (4393451773/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17051797919/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (343690697/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19321032227/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19445277163/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (502541/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (504563/262144) := imul_nn (502541/262144) (504563/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1967/1024) (1011/262144) (by norm_num) hx6
  have hc6 : (-3466164309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-678736939/2000000000) := cos_encl2 _ (1967/1024) (isub (-3466164309/10000000000) (-678736939/2000000000) (imul_py (-3429937257/10000000000) (-3429911747/10000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-9056763/2500000000) (9056763/2500000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9380078987/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2351651261/2500000000) := sin_encl2 _ (1967/1024) (iadd (9380078987/10000000000) (2351651261/2500000000) (imul_nn (4696653543/5000000000) (1878675389/2000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-13228099/10000000000) (13228099/10000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-702593327/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-683103301/5000000000) := imul_px (-702593327/5000000000) (-683103301/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (151046747/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (953361893/2500000000) := imul_nn (151046747/400000000) (953361893/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3129322253/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1977291031/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11548600451/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4651744947/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7 : (1091327/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095937/524288) := imul_nn (1091327/524288) (1095937/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (267/128) (2305/524288) (by norm_num) hx7
  have hc7 : (-496483589/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-244413531/500000000) := cos_encl2 _ (267/128) (isub (-496483589/1000000000) (-244413531/500000000) (imul_py (-2463288531/5000000000) (-615816181/1250000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9564707/2500000000) (9564707/2500000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8680488313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2180972801/2500000000) := sin_encl2 _ (267/128) (iadd (8680488313/10000000000) (2180972801/2500000000) (imul_nn (8702147707/10000000000) (870223181/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-10829697/5000000000) (10829697/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-931161227/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-113732283/625000000) := imul_px (-931161227/5000000000) (-113732283/625000000) hp7 hc7 (by norm_num)
  have hi7 : (3231414397/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (130894143/400000000) := imul_nn (3231414397/10000000000) (130894143/400000000) hp7 hs7 (by norm_num)
  have hS7 : (13784288811/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (349965293/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26328615299/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2653107831/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8 : (2332913/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342671/1048576) := imul_nn (2332913/1048576) (2342671/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2283/1024) (4879/1048576) (by norm_num) hx8
  have hc8 : (-6157656041/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6083999119/10000000000) := cos_encl2 _ (2283/1024) (isub (-6157656041/10000000000) (-6083999119/10000000000) (imul_py (-612086071/1000000000) (-122415889/200000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36795331/10000000000) (36795331/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7879345663/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3968195859/5000000000) := sin_encl2 _ (2283/1024) (iadd (7879345663/10000000000) (3968195859/5000000000) (imul_nn (247119559/312500000) (7907911493/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-1139209/400000000) (1139209/400000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-431889799/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-264544393/1250000000) := imul_px (-431889799/2000000000) (-264544393/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1370438539/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (34790497/125000000) := imul_nn (1370438539/5000000000) (34790497/125000000) hp8 hs8 (by norm_num)
  have hS8 : (1453104977/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (185660259/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29069492377/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2931431807/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9 : (1232411/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237477/524288) := imul_nn (1232411/524288) (1237477/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (603/256) (2533/524288) (by norm_num) hx9
  have hc9 : (-7100121527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-878958049/1250000000) := cos_encl2 _ (603/256) (isub (-7100121527/10000000000) (-878958049/1250000000) (imul_py (-7065934193/10000000000) (-3532925863/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-17093667/5000000000) (17093667/5000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3520988687/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (222197983/312500000) := sin_encl2 _ (603/256) (iadd (3520988687/5000000000) (222197983/312500000) (imul_nn (3538057561/5000000000) (1769049427/2500000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-8534437/2500000000) (8534437/2500000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2346481873/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2303995743/10000000000) := imul_px (-2346481873/10000000000) (-2303995743/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (144210931/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2349857421/10000000000) := imul_nn (144210931/625000000) (2349857421/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9278357943/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9578260833/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31376867273/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31664175491/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10 : (2583257/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2594087/1048576) := imul_nn (2583257/1048576) (2594087/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (79/32) (5415/1048576) (by norm_num) hx10
  have hc10 : (-3926358047/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1947061173/2500000000) := cos_encl2 _ (79/32) (isub (-3926358047/5000000000) (-1947061173/2500000000) (imul_py (-3910266267/5000000000) (-1955107063/2500000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-804589/250000000) (804589/250000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (386977913/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3136251231/5000000000) := sin_encl2 _ (79/32) (iadd (386977913/625000000) (3136251231/5000000000) (imul_nn (779004123/1250000000) (3116058043/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-5048297/1250000000) (5048297/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2461012909/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-9675799/40000000) := imul_px (-2461012909/10000000000) (-9675799/40000000) hp10 hc10 (by norm_num)
  have hi10 : (192306259/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (393155931/2000000000) := imul_nn (192306259/1000000000) (393155931/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (3408672517/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7159311083/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33299929863/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16814977573/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11 : (2690185/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2701175/1048576) := imul_nn (2690185/1048576) (2701175/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5265/2048) (5495/1048576) (by norm_num) hx11
  have hc11 : (-422152397/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8386304347/10000000000) := cos_encl2 _ (5265/2048) (isub (-422152397/500000000) (-8386304347/10000000000) (imul_py (-2103683479/2500000000) (-8414618371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-3539253/1250000000) (3539253/1250000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2679407237/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (680885311/1250000000) := sin_encl2 _ (5265/2048) (iadd (2679407237/5000000000) (680885311/1250000000) (imul_nn (2701455693/5000000000) (675373197/1250000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-2756057/625000000) (2756057/625000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1260971369/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2481636313/10000000000) := imul_px (-1260971369/5000000000) (-2481636313/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (792877771/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (813523163/5000000000) := imul_nn (792877771/5000000000) (813523163/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (536925287/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (467767477/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6977137081/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (68861331/19531250) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp56 rp57 h1 h2
  have hx12 : (1393901/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1399571/524288) := imul_nn (1393901/524288) (1399571/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (341/128) (2835/524288) (by norm_num) hx12
  have hc12 : (-4453089401/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8856346153/10000000000) := cos_encl2 _ (341/128) (isub (-4453089401/5000000000) (-8856346153/10000000000) (imul_py (-8881327399/10000000000) (-2220299389/2500000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-24851403/10000000000) (24851403/10000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4547778791/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (232194729/500000000) := sin_encl2 _ (341/128) (iadd (4547778791/10000000000) (232194729/500000000) (imul_nn (459580309/1000000000) (4595870281/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-48024299/10000000000) (48024299/10000000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1273079321/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2507451801/10000000000) := imul_px (-1273079321/5000000000) (-2507451801/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (321897313/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1327627997/10000000000) := imul_nn (321897313/2500000000) (1327627997/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (874621827/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2170222969/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36173274657/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36584629469/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-269158513/2500000000) (-43047793/500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (7740515569/2000000000) (19649947469/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3819237963/1250000000) (-7522355403/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7072040089/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4174758733/5000000000) := iadd (7072040089/10000000000) (4174758733/5000000000) (iadd (37625943793/10000000000) (19219469539/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37431081/200000000) (466258841/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9074703013/5000000000) (-890201681/500000000) hM hI12 (by norm_num)
  have f3 := icmul (965691939/625000000) (3982883991/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1872025853/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5029629207/10000000000) := isub (1872025853/5000000000) (5029629207/10000000000) (isub (1967558767/1000000000) (20480700231/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7072040089/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1872025853/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (129/256) (65/128) (275/256) (149887/524288) (7072040089/10000000000) (1872025853/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (341/320) ≤ t) (h4 : t ≤ (2739/2560)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (2739/2560) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388935/524288) := imul_nn (387257/524288) (388935/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (379/512) (839/524288) (by norm_num) hx2
  have hc2 : (7372302401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (739389819/1000000000) := cos_encl2 _ (379/512) (isub (7372302401/10000000000) (739389819/1000000000) (imul_nn (461443473/625000000) (7383105023/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-10793167/10000000000) (10793167/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732786151/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3378212323/5000000000) := sin_encl2 _ (379/512) (iadd (6732786151/10000000000) (3378212323/5000000000) (imul_nn (168615027/250000000) (6744609717/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11814929/10000000000) (11814929/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (644606211/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (520004089/1000000000) := imul_nn (644606211/1250000000) (520004089/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (94190293/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4751713309/10000000000) := imul_nn (94190293/200000000) (4751713309/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1894606211/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1520004089/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (94190293/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4751713309/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3 : (1227121/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1232527/1048576) := imul_nn (1227121/1048576) (1232527/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1201/1024) (2703/1048576) (by norm_num) hx3
  have hc3 : (1925734419/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3899008761/10000000000) := cos_encl2 _ (1201/1024) (isub (1925734419/5000000000) (3899008761/10000000000) (imul_nn (3875232361/10000000000) (1937622619/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-23763523/10000000000) (23763523/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (460428689/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2307145871/2500000000) := sin_encl2 _ (1201/1024) (iadd (460428689/500000000) (2307145871/2500000000) (imul_nn (9218563317/10000000000) (9218593947/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9989537/10000000000) (9989537/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1092900531/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2231856191/10000000000) := imul_nn (1092900531/5000000000) (2231856191/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1306521693/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (330161979/625000000) := imul_nn (1306521693/2500000000) (330161979/625000000) hp3 hs3 (by norm_num)
  have hS3 : (69370603/40000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17431897081/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4967800711/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10034304973/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1555739/1048576) := imul_nn (1549029/1048576) (1555739/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (379/256) (3355/1048576) (by norm_num) hx4
  have hc4 : (435089/5000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (933913289/10000000000) := cos_encl2 _ (379/256) (isub (435089/5000000) (933913289/10000000000) (imul_nn (180408667/2000000000) (451023977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6373067/2000000000) (6373067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295223/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2490529637/2500000000) := sin_encl2 _ (379/256) (iadd (9956295223/10000000000) (2490529637/2500000000) (imul_nn (2489795349/2500000000) (79673859/80000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2886173/10000000000) (2886173/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (425765813/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (11548169/250000000) := imul_nn (425765813/10000000000) (11548169/250000000) hp4 hc4 (by norm_num)
  have hi4 : (1217868683/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (307962821/625000000) := imul_nn (1217868683/2500000000) (307962821/625000000) hp4 hs4 (by norm_num)
  have hS4 : (17768416563/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17893823841/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7403538077/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14961710109/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1806113/1048576) := imul_nn (1798367/1048576) (1806113/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (55/32) (3873/1048576) (by norm_num) hx5
  have hc5 : (-1510676999/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143760239/1000000000) := cos_encl2 _ (55/32) (isub (-1510676999/10000000000) (-143760239/1000000000) (imul_py (-1474144723/10000000000) (-737067333/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9133069/2500000000) (9133069/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4942617863/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9896192941/10000000000) := sin_encl2 _ (55/32) (iadd (4942617863/5000000000) (9896192941/10000000000) (imul_nn (9890680599/10000000000) (2472687017/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5444873/10000000000) (5444873/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-667153989/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-156737259/2500000000) := imul_px (-667153989/10000000000) (-156737259/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4311024421/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4370414457/10000000000) := imul_nn (4311024421/10000000000) (4370414457/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8550631287/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3453374961/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (764724023/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9666062283/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6 : (2001867/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2010165/1048576) := imul_nn (2001867/1048576) (2010165/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1959/1024) (4149/1048576) (by norm_num) hx6
  have hc6 : (-3393720131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3319148741/10000000000) := cos_encl2 _ (1959/1024) (isub (-3393720131/10000000000) (-3319148741/10000000000) (imul_py (-1678223787/5000000000) (-1678210649/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37272557/10000000000) (37272557/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9406531879/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (943316717/1000000000) := sin_encl2 _ (1959/1024) (iadd (9406531879/10000000000) (943316717/1000000000) (imul_nn (4709906327/5000000000) (1883977279/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-531231/400000000) (531231/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-34155547/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-52705061/400000000) := imul_px (-34155547/250000000) (-52705061/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3734179117/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3797543369/10000000000) := imul_nn (3734179117/10000000000) (3797543369/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7867520347/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (398731207/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5713069923/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4625933587/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7 : (1087007/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1091553/524288) := imul_nn (1087007/524288) (1091553/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4255/2048) (2273/524288) (by norm_num) hx7
  have hc7 : (-122301913/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602027943/1250000000) := cos_encl2 _ (4255/2048) (isub (-122301913/250000000) (-602027943/1250000000) (imul_py (-2427086421/5000000000) (-2427063611/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18951839/5000000000) (18951839/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2180424753/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8763870773/10000000000) := sin_encl2 _ (4255/2048) (iadd (2180424753/2500000000) (8763870773/10000000000) (imul_nn (874274381/1000000000) (349713039/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10522399/5000000000) (10522399/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-910567389/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-17658459/100000000) := imul_px (-910567389/5000000000) (-17658459/100000000) hp7 hc7 (by norm_num)
  have hi7 : (1598885133/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (815614279/2500000000) := imul_nn (1598885133/5000000000) (815614279/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3478476479/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (709170119/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13025024979/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26392125051/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8 : (1161607/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1166457/524288) := imul_nn (1161607/524288) (1166457/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4547/2048) (2425/524288) (by norm_num) hx8
  have hc8 : (-6084071641/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6010331557/10000000000) := cos_encl2 _ (4547/2048) (isub (-6084071641/10000000000) (-6010331557/10000000000) (imul_py (-6047233943/10000000000) (-1209433851/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18418849/5000000000) (18418849/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3968150053/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7992326091/10000000000) := sin_encl2 _ (4547/2048) (iadd (3968150053/5000000000) (7992326091/10000000000) (imul_nn (7964270501/10000000000) (497772231/625000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5594079/2000000000) (5594079/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1058191093/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1028519389/5000000000) := imul_px (-1058191093/5000000000) (-1028519389/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (679050603/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (695045093/2500000000) := imul_nn (679050603/2500000000) (695045093/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1179752373/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6063181801/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2876625237/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29172305423/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp87 rp88 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1232583/524288) := imul_nn (1227577/524288) (1232583/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4805/2048) (2503/524288) (by norm_num) hx9
  have hc9 : (-1758519167/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965809037/10000000000) := cos_encl2 _ (4805/2048) (isub (-1758519167/2500000000) (-6965809037/10000000000) (imul_py (-6999982739/10000000000) (-3499951483/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34093929/10000000000) (34093929/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7107945391/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587431961/5000000000) := sin_encl2 _ (4805/2048) (iadd (7107945391/10000000000) (3587431961/5000000000) (imul_nn (1785340991/2500000000) (7141445349/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33418573/10000000000) (33418573/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2304788247/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2243572383/10000000000) := imul_px (-2304788247/10000000000) (-2243572383/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1144676081/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2350918653/10000000000) := imul_nn (1144676081/5000000000) (2350918653/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9492735483/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9882791219/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7763901133/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7880806019/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10 : (1286291/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1291629/524288) := imul_nn (1286291/524288) (1291629/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5035/2048) (2669/524288) (by norm_num) hx10
  have hc10 : (-7788351459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7723986011/10000000000) := cos_encl2 _ (5035/2048) (isub (-7788351459/10000000000) (-7723986011/10000000000) (imul_py (-7756218987/10000000000) (-7756118483/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4016559/1250000000) (4016559/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6272411581/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6351462749/10000000000) := sin_encl2 _ (5035/2048) (iadd (6272411581/10000000000) (6351462749/10000000000) (imul_nn (631189627/1000000000) (315598903/500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39484689/10000000000) (39484689/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2418985233/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-589055577/2500000000) := imul_px (-2418985233/10000000000) (-589055577/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1913415699/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (493175439/2500000000) := imul_nn (1913415699/10000000000) (493175439/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (28295001/40000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7526568911/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32969020231/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4186990729/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11 : (2679381/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2690475/1048576) := imul_nn (2679381/1048576) (2690475/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1311/512) (5547/1048576) (by norm_num) hx11
  have hc11 : (-2096981927/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8329736951/10000000000) := cos_encl2 _ (1311/512) (isub (-2096981927/2500000000) (-8329736951/10000000000) (imul_py (-835889081/1000000000) (-8358773849/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14518449/5000000000) (14518449/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1361172079/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5533202713/10000000000) := sin_encl2 _ (1311/512) (iadd (1361172079/2500000000) (5533202713/10000000000) (imul_nn (686113389/1250000000) (5488983917/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11054699/2500000000) (11054699/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2482119191/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1209575483/5000000000) := imul_px (-2482119191/10000000000) (-1209575483/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (79063259/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1637361351/10000000000) := imul_nn (79063259/500000000) (1637361351/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4591631059/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1021483589/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34550285411/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35133287183/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp93 rp94 h1 h2
  have hx12 : (1388303/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1393905/524288) := imul_nn (1388303/524288) (1393905/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2717/1024) (2801/524288) (by norm_num) hx12
  have hc12 : (-8856507859/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1761251711/2000000000) := cos_encl2 _ (2717/1024) (isub (-8856507859/10000000000) (-1761251711/2000000000) (imul_py (-353257849/400000000) (-8831320189/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-12530817/5000000000) (12530817/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4643759361/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (236909501/500000000) := sin_encl2 _ (2717/1024) (iadd (4643759361/10000000000) (236909501/500000000) (imul_nn (4690941217/10000000000) (1172752041/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1474433/312500000) (1474433/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-39179691/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-122266741/500000000) := imul_px (-39179691/156250000) (-122266741/500000000) hp12 hc12 (by norm_num)
  have hi12 : (51579437/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (670750409/5000000000) := imul_nn (51579437/400000000) (670750409/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (416826167/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4259333/16000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4479971417/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36474788001/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp95 rp96 h1 h2
  have hx13 : (2866013/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2877603/1048576) := imul_nn (2866013/1048576) (2877603/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5609/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-1844248897/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4588887007/5000000000) := cos_encl2 _ (5609/2048) (isub (-1844248897/2000000000) (-4588887007/5000000000) (imul_py (-1839915899/2000000000) (-2299859751/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-2166499/1000000000) (2166499/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (967317203/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1985506209/5000000000) := sin_encl2 _ (5609/2048) (iadd (967317203/2500000000) (1985506209/5000000000) (imul_nn (3920110681/10000000000) (3920170549/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-50841869/10000000000) (50841869/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1253387717/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2445457161/10000000000) := imul_px (-1253387717/5000000000) (-2445457161/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1030983233/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (215902233/2000000000) := imul_nn (1030983233/10000000000) (215902233/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-422644599/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (54156491/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36870754569/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18777149583/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp98 rp99 h1 h2
  have hx14 : (368595/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (370093/131072) := imul_nn (368595/131072) (370093/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5771/2048) (749/131072) (by norm_num) hx14
  have hc14 : (-237468977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2365562377/2500000000) := cos_encl2 _ (5771/2048) (isub (-237468977/250000000) (-2365562377/2500000000) (imul_py (-9480581691/10000000000) (-9480426897/10000000000) pt97.1 hd14.1 (by norm_num)) (imul_px (-18177389/10000000000) (18177389/10000000000) pt97.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1563371087/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1617573049/5000000000) := sin_encl2 _ (5771/2048) (iadd (1563371087/5000000000) (1617573049/5000000000) (imul_nn (3180918167/10000000000) (636194021/2000000000) pt97.2 hd14.1 (by norm_num)) (imul_nx (-54175993/10000000000) (54175993/10000000000) pt97.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2486846381/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-606683151/2500000000) := imul_px (-2486846381/10000000000) (-606683151/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (801898869/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (846985517/10000000000) := imul_nn (801898869/10000000000) (846985517/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-145474549/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-27626333/125000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18836326719/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38401284683/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp101 rp102 h1 h2
  have hx15 : (378243/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (379773/131072) := imul_nn (378243/131072) (379773/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2961/1024) (765/131072) (by norm_num) hx15
  have hc15 : (-4851792727/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-604658877/625000000) := cos_encl2 _ (2961/1024) (isub (-4851792727/5000000000) (-604658877/625000000) (imul_py (-4844573129/5000000000) (-2422245307/2500000000) pt100.1 hd15.1 (by norm_num)) (imul_px (-3609799/2500000000) (3609799/2500000000) pt100.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2417360559/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (316312981/1250000000) := sin_encl2 _ (2961/1024) (iadd (2417360559/10000000000) (316312981/1250000000) (imul_nn (1236955567/5000000000) (2473953273/10000000000) pt100.2 hd15.1 (by norm_num)) (imul_nx (-2262023/400000000) (2262023/400000000) pt100.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2453006133/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-478892603/2000000000) := imul_px (-2453006133/10000000000) (-478892603/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (299150101/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (79961957/1250000000) := imul_nn (299150101/5000000000) (79961957/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-5362497113/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-920913931/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (956773841/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (39040980339/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1115169213/5000000000) (41239907/156250000) hM hS15 (by norm_num)
  have e2 := imul_nn (10195621243/2500000000) (41770798887/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7359018399/2000000000) (-1436677809/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6217731403/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (849320771/1000000000) := iadd (6217731403/10000000000) (849320771/1000000000) (iadd (21506411699/5000000000) (8882030587/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2868726483/5000000000) (-2453372269/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-19215482511/10000000000) (-18537493169/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (897450303/1000000000) (239885871/250000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3204605363/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5334234943/10000000000) := isub (3204605363/10000000000) (5334234943/10000000000) (isub (12800040203/10000000000) (14308737973/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6217731403/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3204605363/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (65/128) (33/64) (2739/2560) (530147/2097152) (6217731403/10000000000) (3204605363/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2739/2560) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2739/2560) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2 : (777637/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780891/1048576) := imul_nn (777637/1048576) (780891/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (761/1024) (1627/1048576) (by norm_num) hx2
  have hc2 : (3676403129/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7373812411/10000000000) := cos_encl2 _ (761/1024) (isub (3676403129/5000000000) (7373812411/10000000000) (imul_nn (3681652451/5000000000) (7363313767/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-2624661/2500000000) (2624661/2500000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6754777661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6777636057/10000000000) := sin_encl2 _ (761/1024) (iadd (6754777661/10000000000) (6777636057/10000000000) (imul_nn (3383101393/5000000000) (1691552733/2500000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-91401/80000000) (91401/80000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5143212337/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (12964787/25000000) := imul_nn (5143212337/10000000000) (12964787/25000000) hp2 hc2 (by norm_num)
  have hi2 : (944979497/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2383315521/5000000000) := imul_nn (944979497/2000000000) (2383315521/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15143212337/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (37964787/25000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (944979497/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2383315521/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3 : (1232411/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1232411/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (603/512) (2533/1048576) (by norm_num) hx3
  have hc3 : (951965243/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3852500961/10000000000) := cos_encl2 _ (603/512) (isub (951965243/2500000000) (3852500961/10000000000) (imul_nn (1915087689/5000000000) (766037311/2000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-11157203/5000000000) (11157203/5000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9228126703/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2311664623/2500000000) := sin_encl2 _ (603/512) (iadd (9228126703/10000000000) (2311664623/2500000000) (imul_nn (9237379121/10000000000) (4618703037/5000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-4626209/5000000000) (4626209/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (43221051/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (34456787/156250000) := imul_nn (43221051/200000000) (34456787/156250000) hp3 hc3 (by norm_num)
  have hi3 : (209487341/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5292938093/10000000000) := imul_nn (209487341/400000000) (5292938093/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17304264887/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1086946823/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (996208101/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2011913827/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4 : (1555275/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561781/1048576) := imul_nn (1555275/1048576) (1561781/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (761/512) (3253/1048576) (by norm_num) hx4
  have hc4 : (406380723/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174918069/2000000000) := cos_encl2 _ (761/512) (isub (406380723/5000000000) (174918069/2000000000) (imul_nn (168734773/2000000000) (421838963/5000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-30912419/10000000000) (30912419/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (398467261/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4983482083/5000000000) := sin_encl2 _ (761/512) (iadd (398467261/400000000) (4983482083/5000000000) (imul_nn (996429887/1000000000) (9964346821/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-523469/2000000000) (523469/2000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1553409/39062500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43258479/1000000000) := imul_nn (1553409/39062500) (43258479/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4874110173/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4929801847/10000000000) := imul_nn (4874110173/10000000000) (4929801847/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17701937591/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8911866979/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14836191183/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7494685491/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5 : (1805619/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813197/1048576) := imul_nn (1805619/1048576) (1813197/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1767/1024) (3789/1048576) (by norm_num) hx5
  have hc5 : (-788712491/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1506009529/10000000000) := cos_encl2 _ (1767/1024) (isub (-788712491/5000000000) (-1506009529/10000000000) (imul_py (-1541722289/10000000000) (-770856111/5000000000) pt61.1 hd5.1 (by norm_num)) (imul_px (-35702693/10000000000) (35702693/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9874804411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (494300543/500000000) := sin_encl2 _ (1767/1024) (iadd (9874804411/10000000000) (494300543/500000000) (imul_nn (4940187691/5000000000) (9880439889/10000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-5570971/10000000000) (5570971/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-696631623/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-131356379/2000000000) := imul_px (-696631623/10000000000) (-131356379/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (269154703/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4365917787/10000000000) := imul_nn (269154703/625000000) (4365917787/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1062831623/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17166952063/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19142666431/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19355288769/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6 : (502541/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (504563/262144) := imul_nn (502541/262144) (504563/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1967/1024) (1011/262144) (by norm_num) hx6
  have hc6 : (-3466164309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-678736939/2000000000) := cos_encl2 _ (1967/1024) (isub (-3466164309/10000000000) (-678736939/2000000000) (imul_py (-3429937257/10000000000) (-3429911747/10000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-9056763/2500000000) (9056763/2500000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9380078987/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2351651261/2500000000) := sin_encl2 _ (1967/1024) (iadd (9380078987/10000000000) (2351651261/2500000000) (imul_nn (4696653543/5000000000) (1878675389/2000000000) pt62.2 hd6.1 (by norm_num)) (imul_nx (-13228099/10000000000) (13228099/10000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-348846497/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1347215603/10000000000) := imul_px (-348846497/2500000000) (-1347215603/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3723677921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (47335627/125000000) := imul_nn (3723677921/10000000000) (47335627/125000000) hp6 hs6 (by norm_num)
  have hS6 : (780495999/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (790986823/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (714573261/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23142138929/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7 : (1091327/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095937/524288) := imul_nn (1091327/524288) (1095937/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (267/128) (2305/524288) (by norm_num) hx7
  have hc7 : (-496483589/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-244413531/500000000) := cos_encl2 _ (267/128) (isub (-496483589/1000000000) (-244413531/500000000) (imul_py (-2463288531/5000000000) (-615816181/1250000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9564707/2500000000) (9564707/2500000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8680488313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2180972801/2500000000) := sin_encl2 _ (267/128) (iadd (8680488313/10000000000) (2180972801/2500000000) (imul_nn (8702147707/10000000000) (870223181/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-10829697/5000000000) (10829697/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-115513771/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-224032703/1250000000) := imul_px (-115513771/625000000) (-224032703/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (636532111/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3247574237/10000000000) := imul_nn (636532111/2000000000) (3247574237/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3440424911/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3506868709/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26049004907/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13194856583/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8 : (2332913/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342671/1048576) := imul_nn (2332913/1048576) (2342671/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2283/1024) (4879/1048576) (by norm_num) hx8
  have hc8 : (-6157656041/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6083999119/10000000000) := cos_encl2 _ (2283/1024) (isub (-6157656041/10000000000) (-6083999119/10000000000) (imul_py (-612086071/1000000000) (-122415889/200000000) pt64.1 hd8.1 (by norm_num)) (imul_px (-36795331/10000000000) (36795331/10000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7879345663/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3968195859/5000000000) := sin_encl2 _ (2283/1024) (iadd (7879345663/10000000000) (3968195859/5000000000) (imul_nn (247119559/312500000) (7907911493/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_nx (-1139209/400000000) (1139209/400000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2141978977/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-416450307/2000000000) := imul_px (-2141978977/10000000000) (-416450307/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2696709727/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (690180813/2500000000) := imul_nn (2696709727/10000000000) (690180813/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11619720667/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11945223301/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14372857317/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14575218209/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp87 rp88 h1 h2
  have hx9 : (1232411/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237477/524288) := imul_nn (1232411/524288) (1237477/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (603/256) (2533/524288) (by norm_num) hx9
  have hc9 : (-7100121527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-878958049/1250000000) := cos_encl2 _ (603/256) (isub (-7100121527/10000000000) (-878958049/1250000000) (imul_py (-7065934193/10000000000) (-3532925863/5000000000) pt65.1 hd9.1 (by norm_num)) (imul_px (-17093667/5000000000) (17093667/5000000000) pt65.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3520988687/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (222197983/312500000) := sin_encl2 _ (603/256) (iadd (3520988687/5000000000) (222197983/312500000) (imul_nn (3538057561/5000000000) (1769049427/2500000000) pt65.2 hd9.1 (by norm_num)) (imul_nx (-8534437/2500000000) (8534437/2500000000) pt65.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2326428531/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-566195827/2500000000) := imul_px (-2326428531/10000000000) (-566195827/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (45362099/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2329775231/10000000000) := imul_nn (45362099/200000000) (2329775231/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1161661517/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9680439993/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (484590931/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31480211649/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10 : (2583257/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2594087/1048576) := imul_nn (2583257/1048576) (2594087/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (79/32) (5415/1048576) (by norm_num) hx10
  have hc10 : (-3926358047/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1947061173/2500000000) := cos_encl2 _ (79/32) (isub (-3926358047/5000000000) (-1947061173/2500000000) (imul_py (-3910266267/5000000000) (-1955107063/2500000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-804589/250000000) (804589/250000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (386977913/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3136251231/5000000000) := sin_encl2 _ (79/32) (iadd (386977913/625000000) (3136251231/5000000000) (imul_nn (779004123/1250000000) (3116058043/5000000000) pt66.2 hd10.1 (by norm_num)) (imul_nx (-5048297/1250000000) (5048297/1250000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1219488127/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2375824589/10000000000) := imul_px (-1219488127/5000000000) (-2375824589/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1888778131/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (487044367/2500000000) := imul_nn (1888778131/10000000000) (487044367/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3427157941/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1826153851/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6580519543/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33428389117/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11 : (2690185/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2701175/1048576) := imul_nn (2690185/1048576) (2701175/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5265/2048) (5495/1048576) (by norm_num) hx11
  have hc11 : (-422152397/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8386304347/10000000000) := cos_encl2 _ (5265/2048) (isub (-422152397/500000000) (-8386304347/10000000000) (imul_py (-2103683479/2500000000) (-8414618371/10000000000) pt67.1 hd11.1 (by norm_num)) (imul_px (-3539253/1250000000) (3539253/1250000000) pt67.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2679407237/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (680885311/1250000000) := sin_encl2 _ (5265/2048) (iadd (2679407237/5000000000) (680885311/1250000000) (imul_nn (2701455693/5000000000) (675373197/1250000000) pt67.2 hd11.1 (by norm_num)) (imul_nx (-2756057/625000000) (2756057/625000000) pt67.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2498430131/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-487115893/2000000000) := imul_px (-2498430131/10000000000) (-487115893/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (778162701/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (402969257/2500000000) := imul_nn (778162701/5000000000) (402969257/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4355885751/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4869035939/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34458923117/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7008053229/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp93 rp94 h1 h2
  have hx12 : (1393901/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1399571/524288) := imul_nn (1393901/524288) (1399571/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (341/128) (2835/524288) (by norm_num) hx12
  have hc12 : (-4453089401/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8856346153/10000000000) := cos_encl2 _ (341/128) (isub (-4453089401/5000000000) (-8856346153/10000000000) (imul_py (-8881327399/10000000000) (-2220299389/2500000000) pt68.1 hd12.1 (by norm_num)) (imul_px (-24851403/10000000000) (24851403/10000000000) pt68.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4547778791/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (232194729/500000000) := sin_encl2 _ (341/128) (iadd (4547778791/10000000000) (232194729/500000000) (imul_nn (459580309/1000000000) (4595870281/10000000000) pt68.2 hd12.1 (by norm_num)) (imul_nx (-48024299/10000000000) (48024299/10000000000) pt68.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1260781659/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2459243217/10000000000) := imul_px (-1260781659/5000000000) (-2459243217/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1262833899/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (657401703/5000000000) := imul_nn (1262833899/10000000000) (657401703/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1834322433/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1204896361/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4465219627/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36355069551/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp95 rp96 h1 h2
  have hx13 : (1438801/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1444783/524288) := imul_nn (1438801/524288) (1444783/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (11/4) (2991/524288) (by norm_num) hx13
  have hc13 : (-289524909/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4610550037/5000000000) := cos_encl2 _ (11/4) (isub (-289524909/312500000) (-4610550037/5000000000) (imul_py (-9243023787/10000000000) (-73942987/80000000) pt69.1 hd13.1 (by norm_num)) (imul_px (-21773301/10000000000) (21773301/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3675603/9765625) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3869340261/10000000000) := sin_encl2 _ (11/4) (iadd (3675603/9765625) (3869340261/10000000000) (imul_nn (954136953/2500000000) (3816609921/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-2636517/500000000) (2636517/500000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-503723023/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-98280063/400000000) := imul_px (-503723023/2000000000) (-98280063/400000000) hp13 hc13 (by norm_num)
  have hi13 : (125360659/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1051871809/10000000000) := imul_nn (125360659/1250000000) (1051871809/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-342146341/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-47208853/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2295290143/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (467586767/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp98 rp99 h1 h2
  have hx14 : (2960421/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2972635/1048576) := imul_nn (2960421/1048576) (2972635/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2897/1024) (6107/1048576) (by norm_num) hx14
  have hc14 : (-953361187/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4748820241/5000000000) := cos_encl2 _ (2897/1024) (isub (-953361187/1000000000) (-4748820241/5000000000) (imul_py (-951570687/1000000000) (-4757772741/5000000000) pt70.1 hd14.1 (by norm_num)) (imul_px (-3581/2000000) (3581/2000000) pt70.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (603765581/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3129720697/10000000000) := sin_encl2 _ (2897/1024) (iadd (603765581/2000000000) (3129720697/10000000000) (imul_nn (307424823/1000000000) (768575093/2500000000) pt70.2 hd14.1 (by norm_num)) (imul_nx (-2216813/400000000) (2216813/400000000) pt70.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2495971103/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1217904569/5000000000) := imul_px (-2495971103/10000000000) (-1217904569/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (48388917/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (204846089/2500000000) := imul_nn (48388917/625000000) (204846089/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-636052757/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2483017991/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (117183953/31250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9556581429/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp101 rp102 h1 h2
  have hx15 : (1519073/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1525279/524288) := imul_nn (1519073/524288) (1525279/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2973/1024) (3103/524288) (by norm_num) hx15
  have hc15 : (-2432860259/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9703332649/10000000000) := cos_encl2 _ (2973/1024) (isub (-2432860259/2500000000) (-9703332649/10000000000) (imul_py (-9717471941/10000000000) (-607331359/625000000) pt103.1 hd15.1 (by norm_num)) (imul_px (-2793819/2000000000) (2793819/2000000000) pt103.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1151343547/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (604438551/2500000000) := sin_encl2 _ (2973/1024) (iadd (1151343547/5000000000) (604438551/2500000000) (imul_nn (2360199979/10000000000) (2360241319/10000000000) pt103.2 hd15.1 (by norm_num)) (imul_nx (-11502577/2000000000) (11502577/2000000000) pt103.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-615011963/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1200794367/5000000000) := imul_px (-615011963/2500000000) (-1200794367/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (113983671/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (305596623/5000000000) := imul_nn (113983671/2000000000) (305596623/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5640311637/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-195384269/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7613756663/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19418759481/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp105 rp106 h1 h2
  have hx16 : (777511/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (780761/262144) := imul_nn (777511/262144) (780761/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6087/2048) (1625/262144) (by norm_num) hx16
  have hc16 : (-2466817909/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9846177723/10000000000) := cos_encl2 _ (6087/2048) (isub (-2466817909/2500000000) (-9846177723/10000000000) (imul_py (-985681937/1000000000) (-9856629989/10000000000) pt104.1 hd16.1 (by norm_num)) (imul_px (-5226133/5000000000) (5226133/5000000000) pt104.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (406254831/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (218406783/1250000000) := sin_encl2 _ (6087/2048) (iadd (406254831/2500000000) (218406783/1250000000) (imul_nn (337224119/2000000000) (1686152993/10000000000) pt104.2 hd16.1 (by norm_num)) (imul_nx (-61101271/10000000000) (61101271/10000000000) pt104.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2413960433/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2357181689/10000000000) := imul_px (-2413960433/10000000000) (-2357181689/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (389030739/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (427453791/10000000000) := imul_nn (389030739/10000000000) (427453791/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-805427207/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3620894207/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19228907027/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39264972753/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (3507741263/10000000000) (792842407/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (41146856521/10000000000) (843583399/200000000) hT hI16 (by norm_num)
  have e3 := icmul (-2413960433/625000000) (-2357181689/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (753903857/1250000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8428474961/10000000000) := iadd (753903857/1250000000) (8428474961/10000000000) (iadd (5581824723/1250000000) (9228676397/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2163012519/2500000000) (-3874073919/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-19325728777/10000000000) (-9314001841/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (389030739/625000000) (427453791/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (62733859/200000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1070617823/2000000000) := isub (62733859/200000000) (1070617823/2000000000) (isub (4987976803/5000000000) (11577580939/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (753903857/1250000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (62733859/200000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (65/128) (33/64) (275/256) (4104431/16777216) (753903857/1250000000) (62733859/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (2739/2560) with g2 | g2
    · 
      rcases le_total σ (129/256) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (129/256) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (2739/2560) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (341/320) ≤ |s.im| → |s.im| ≤ (275/256) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c35
end EM

#print axioms EM.RB_T110_c35.zeta_ne_zero_rect
