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

namespace RB_T110_c37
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

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3875245237/10000000000) ≤ Real.cos (1201/1024) ∧ Real.cos (1201/1024) ≤ (1937622619/5000000000)) ∧ ((4609296973/5000000000) ≤ Real.sin (1201/1024) ∧ Real.sin (1201/1024) ≤ (9218593947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((902047953/10000000000) ≤ Real.cos (379/256) ∧ Real.cos (379/256) ≤ (451023977/5000000000)) ∧ ((4979616187/5000000000) ≤ Real.sin (379/256) ∧ Real.sin (379/256) ≤ (79673859/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1474144723/10000000000) ≤ Real.cos (55/32) ∧ Real.cos (55/32) ≤ (-737072361/5000000000)) ∧ ((9890748067/10000000000) ≤ Real.sin (55/32) ∧ Real.sin (55/32) ≤ (2472687017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1678223787/5000000000) ≤ Real.cos (1959/1024) ∧ Real.cos (1959/1024) ≤ (-3356447573/10000000000)) ∧ ((4709943197/5000000000) ≤ Real.sin (1959/1024) ∧ Real.sin (1959/1024) ≤ (1883977279/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2427086421/5000000000) ≤ Real.cos (4255/2048) ∧ Real.cos (4255/2048) ≤ (-4854172841/10000000000)) ∧ ((4371412987/5000000000) ≤ Real.sin (4255/2048) ∧ Real.sin (4255/2048) ≤ (349713039/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6047233943/10000000000) ≤ Real.cos (4547/2048) ∧ Real.cos (4547/2048) ≤ (-3023616971/5000000000)) ∧ ((1592871139/2000000000) ≤ Real.sin (4547/2048) ∧ Real.sin (4547/2048) ≤ (497772231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6999982739/10000000000) ≤ Real.cos (4805/2048) ∧ Real.cos (4805/2048) ≤ (-3499991369/5000000000)) ∧ ((1785361337/2500000000) ≤ Real.sin (4805/2048) ∧ Real.sin (4805/2048) ≤ (7141445349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7756218987/10000000000) ≤ Real.cos (5035/2048) ∧ Real.cos (5035/2048) ≤ (-3878109493/5000000000)) ∧ ((6311978059/10000000000) ≤ Real.sin (5035/2048) ∧ Real.sin (5035/2048) ≤ (315598903/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((3681656883/5000000000) ≤ Real.cos (761/1024) ∧ Real.cos (761/1024) ≤ (7363313767/10000000000)) ∧ ((6766210931/10000000000) ≤ Real.sin (761/1024) ∧ Real.sin (761/1024) ≤ (1691552733/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((1915093277/5000000000) ≤ Real.cos (603/512) ∧ Real.cos (603/512) ≤ (766037311/2000000000)) ∧ ((9237406073/10000000000) ≤ Real.sin (603/512) ∧ Real.sin (603/512) ≤ (4618703037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((33747117/400000000) ≤ Real.cos (761/512) ∧ Real.cos (761/512) ≤ (421838963/5000000000)) ∧ ((498217341/500000000) ≤ Real.sin (761/512) ∧ Real.sin (761/512) ≤ (9964346821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-1541722289/10000000000) ≤ Real.cos (1767/1024) ∧ Real.cos (1767/1024) ≤ (-96357643/625000000)) ∧ ((617527493/625000000) ≤ Real.sin (1767/1024) ∧ Real.sin (1767/1024) ≤ (9880439889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-3429937257/10000000000) ≤ Real.cos (1967/1024) ∧ Real.cos (1967/1024) ≤ (-428742157/1250000000)) ∧ ((587086059/625000000) ≤ Real.sin (1967/1024) ∧ Real.sin (1967/1024) ≤ (1878675389/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-2463288531/5000000000) ≤ Real.cos (267/128) ∧ Real.cos (267/128) ≤ (-4926577061/10000000000)) ∧ ((8702231809/10000000000) ≤ Real.sin (267/128) ∧ Real.sin (267/128) ≤ (870223181/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-612086071/1000000000) ≤ Real.cos (2283/1024) ∧ Real.cos (2283/1024) ≤ (-6120860709/10000000000)) ∧ ((1976977873/2500000000) ≤ Real.sin (2283/1024) ∧ Real.sin (2283/1024) ≤ (7907911493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-7065934193/10000000000) ≤ Real.cos (603/256) ∧ Real.cos (603/256) ≤ (-441620887/625000000)) ∧ ((7076197707/10000000000) ≤ Real.sin (603/256) ∧ Real.sin (603/256) ≤ (1769049427/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-3910266267/5000000000) ≤ Real.cos (79/32) ∧ Real.cos (79/32) ≤ (-7820532533/10000000000)) ∧ ((1246423217/2000000000) ≤ Real.sin (79/32) ∧ Real.sin (79/32) ≤ (3116058043/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-2103683479/2500000000) ≤ Real.cos (5265/2048) ∧ Real.cos (5265/2048) ≤ (-1682946783/2000000000)) ∧ ((216119423/400000000) ≤ Real.sin (5265/2048) ∧ Real.sin (5265/2048) ≤ (675373197/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-8881327399/10000000000) ≤ Real.cos (341/128) ∧ Real.cos (341/128) ≤ (-4440663699/5000000000)) ∧ ((114896757/250000000) ≤ Real.sin (341/128) ∧ Real.sin (341/128) ≤ (4595870281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((1474643461/2000000000) ≤ Real.cos (1519/2048) ∧ Real.cos (1519/2048) ≤ (3686608653/5000000000)) ∧ ((6755417571/10000000000) ≤ Real.sin (1519/2048) ∧ Real.sin (1519/2048) ≤ (1688854393/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((3852727377/10000000000) ≤ Real.cos (2407/2048) ∧ Real.cos (2407/2048) ≤ (1926363689/5000000000)) ∧ ((9228027511/10000000000) ≤ Real.sin (2407/2048) ∧ Real.sin (2407/2048) ≤ (1153503439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((174573337/2000000000) ≤ Real.cos (1519/1024) ∧ Real.cos (1519/1024) ≤ (436433343/5000000000)) ∧ ((2490458087/2500000000) ≤ Real.sin (1519/1024) ∧ Real.sin (1519/1024) ≤ (9961832349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-753971157/5000000000) ≤ Real.cos (3527/2048) ∧ Real.cos (3527/2048) ≤ (-1507942313/10000000000)) ∧ ((4942825861/5000000000) ≤ Real.sin (3527/2048) ∧ Real.sin (3527/2048) ≤ (9885651723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-13254759/39062500) ≤ Real.cos (1963/1024) ∧ Real.cos (1963/1024) ≤ (-3393218303/10000000000)) ∧ ((2351675859/2500000000) ≤ Real.sin (1963/1024) ∧ Real.sin (1963/1024) ≤ (9406703437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-4892546469/10000000000) ≤ Real.cos (533/256) ∧ Real.cos (533/256) ≤ (-1223136617/2500000000)) ∧ ((8721409809/10000000000) ≤ Real.sin (533/256) ∧ Real.sin (533/256) ≤ (872140981/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-760271881/1250000000) ≤ Real.cos (1139/512) ∧ Real.cos (1139/512) ≤ (-6082175047/10000000000)) ∧ ((7937704119/10000000000) ≤ Real.sin (1139/512) ∧ Real.sin (1139/512) ≤ (198442603/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-1758692373/2500000000) ≤ Real.cos (4815/2048) ∧ Real.cos (4815/2048) ≤ (-7034769491/10000000000)) ∧ ((1776795187/2500000000) ≤ Real.sin (4815/2048) ∧ Real.sin (4815/2048) ≤ (7107180749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-7786946609/10000000000) ≤ Real.cos (5045/2048) ∧ Real.cos (5045/2048) ≤ (-486684163/625000000)) ∧ ((3137015401/5000000000) ≤ Real.sin (5045/2048) ∧ Real.sin (5045/2048) ≤ (6274030803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-8385592737/10000000000) ≤ Real.cos (2627/1024) ∧ Real.cos (2627/1024) ≤ (-262049773/312500000)) ∧ ((1362025937/2500000000) ≤ Real.sin (2627/1024) ∧ Real.sin (2627/1024) ≤ (5448103749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-8856514561/10000000000) ≤ Real.cos (5445/2048) ∧ Real.cos (5445/2048) ≤ (-1729788/1953125)) ∧ ((4643506201/10000000000) ≤ Real.sin (5445/2048) ∧ Real.sin (5445/2048) ≤ (2321753101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-9220502299/10000000000) ≤ Real.cos (1405/512) ∧ Real.cos (1405/512) ≤ (-4610251149/5000000000)) ∧ ((967675609/2500000000) ≤ Real.sin (1405/512) ∧ Real.sin (1405/512) ≤ (3870702437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((7343459311/10000000000) ≤ Real.cos (191/256) ∧ Real.cos (191/256) ≤ (458966207/625000000)) ∧ ((6787754071/10000000000) ≤ Real.sin (191/256) ∧ Real.sin (191/256) ≤ (848469259/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((473129569/1250000000) ≤ Real.cos (1211/1024) ∧ Real.cos (1211/1024) ≤ (3785036553/10000000000)) ∧ ((9255997963/10000000000) ≤ Real.sin (1211/1024) ∧ Real.sin (1211/1024) ≤ (2313999491/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((196319733/2500000000) ≤ Real.cos (191/128) ∧ Real.cos (191/128) ≤ (785278933/10000000000)) ∧ ((155767487/156250000) ≤ Real.sin (191/128) ∧ Real.sin (191/128) ≤ (9969119169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-700643519/2000000000) ≤ Real.cos (1975/1024) ∧ Real.cos (1975/1024) ≤ (-1751608797/5000000000)) ∧ ((936629417/1000000000) ≤ Real.sin (1975/1024) ∧ Real.sin (1975/1024) ≤ (9366294171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-1000574051/2000000000) ≤ Real.cos (2145/1024) ∧ Real.cos (2145/1024) ≤ (-2501435127/5000000000)) ∧ ((8658596261/10000000000) ≤ Real.sin (2145/1024) ∧ Real.sin (2145/1024) ≤ (4329298131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-3095063267/5000000000) ≤ Real.cos (573/256) ∧ Real.cos (573/256) ≤ (-6190126533/10000000000)) ∧ ((3926905063/5000000000) ≤ Real.sin (573/256) ∧ Real.sin (573/256) ≤ (7853810127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-356734983/500000000) ≤ Real.cos (1211/512) ∧ Real.cos (1211/512) ≤ (-7134699659/10000000000)) ∧ ((7006858123/10000000000) ≤ Real.sin (1211/512) ∧ Real.sin (1211/512) ≤ (1751714531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-3940509583/5000000000) ≤ Real.cos (1269/512) ∧ Real.cos (1269/512) ≤ (-1576203833/2000000000)) ∧ ((3077723871/5000000000) ≤ Real.sin (1269/512) ∧ Real.sin (1269/512) ≤ (6155447743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-8469692283/10000000000) ≤ Real.cos (2643/1024) ∧ Real.cos (2643/1024) ≤ (-4234846141/5000000000)) ∧ ((1063283831/2000000000) ≤ Real.sin (2643/1024) ∧ Real.sin (2643/1024) ≤ (1329104789/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-4465091863/5000000000) ≤ Real.cos (2739/1024) ∧ Real.cos (2739/1024) ≤ (-357207349/400000000)) ∧ ((281262629/625000000) ≤ Real.sin (2739/1024) ∧ Real.sin (2739/1024) ≤ (900040413/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((7323541827/10000000000) ≤ Real.cos (767/1024) ∧ Real.cos (767/1024) ≤ (1830885457/2500000000)) ∧ ((6809238951/10000000000) ≤ Real.sin (767/1024) ∧ Real.sin (767/1024) ≤ (851154869/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((726852979/10000000000) ≤ Real.cos (767/512) ∧ Real.cos (767/512) ≤ (36342649/500000000)) ∧ ((1994709851/2000000000) ≤ Real.sin (767/512) ∧ Real.sin (767/512) ≤ (1246693657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-419164533/2500000000) ≤ Real.cos (1781/1024) ∧ Real.cos (1781/1024) ≤ (-1676658131/10000000000)) ∧ ((4929219449/5000000000) ≤ Real.sin (1781/1024) ∧ Real.sin (1781/1024) ≤ (9858438899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-715256823/2000000000) ≤ Real.cos (1983/1024) ∧ Real.cos (1983/1024) ≤ (-1788142057/5000000000)) ∧ ((4669319863/5000000000) ≤ Real.sin (1983/1024) ∧ Real.sin (1983/1024) ≤ (9338639727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-6258914189/10000000000) ≤ Real.cos (2301/1024) ∧ Real.cos (2301/1024) ≤ (-1564728547/2500000000)) ∧ ((311964083/400000000) ≤ Real.sin (2301/1024) ∧ Real.sin (2301/1024) ≤ (1949775519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-7199396723/10000000000) ≤ Real.cos (4863/2048) ∧ Real.cos (4863/2048) ≤ (-3599698361/5000000000)) ∧ ((6940366477/10000000000) ≤ Real.sin (4863/2048) ∧ Real.sin (4863/2048) ≤ (3470183239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-8523760133/10000000000) ≤ Real.cos (5307/2048) ∧ Real.cos (5307/2048) ≤ (-2130940033/2500000000)) ∧ ((2614646879/5000000000) ≤ Real.sin (5307/2048) ∧ Real.sin (5307/2048) ≤ (5229293759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-280562799/312500000) ≤ Real.cos (1375/512) ∧ Real.cos (1375/512) ≤ (-8978009567/10000000000)) ∧ ((2202007277/5000000000) ≤ Real.sin (1375/512) ∧ Real.sin (1375/512) ≤ (880802911/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-2331161733/2500000000) ≤ Real.cos (5677/2048) ∧ Real.cos (5677/2048) ≤ (-9324646931/10000000000)) ∧ ((3612611189/10000000000) ≤ Real.sin (5677/2048) ∧ Real.sin (5677/2048) ≤ (361261119/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((7333508437/10000000000) ≤ Real.cos (1531/2048) ∧ Real.cos (1531/2048) ≤ (3666754219/5000000000)) ∧ ((1359700761/2000000000) ≤ Real.sin (1531/2048) ∧ Real.sin (1531/2048) ≤ (3399251903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((3762427643/10000000000) ≤ Real.cos (2427/2048) ∧ Real.cos (2427/2048) ≤ (940606911/2500000000)) ∧ ((9265211181/10000000000) ≤ Real.sin (2427/2048) ∧ Real.sin (2427/2048) ≤ (4632605591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((1890173/25000000) ≤ Real.cos (1531/1024) ∧ Real.cos (1531/1024) ≤ (756069201/10000000000)) ∧ ((2492844251/2500000000) ≤ Real.sin (1531/1024) ∧ Real.sin (1531/1024) ≤ (1994275401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-205369071/1250000000) ≤ Real.cos (3555/2048) ∧ Real.cos (3555/2048) ≤ (-1642952567/10000000000)) ∧ ((4932056033/5000000000) ≤ Real.sin (3555/2048) ∧ Real.sin (3555/2048) ≤ (9864112067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-3539777861/10000000000) ≤ Real.cos (1979/1024) ∧ Real.cos (1979/1024) ≤ (-176988893/500000000)) ∧ ((4676269151/5000000000) ≤ Real.sin (1979/1024) ∧ Real.sin (1979/1024) ≤ (9352538303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-5036654641/10000000000) ≤ Real.cos (2149/1024) ∧ Real.cos (2149/1024) ≤ (-62958183/125000000)) ∧ ((8638987789/10000000000) ≤ Real.sin (2149/1024) ∧ Real.sin (2149/1024) ≤ (863898779/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-3112290233/5000000000) ≤ Real.cos (4593/2048) ∧ Real.cos (4593/2048) ≤ (-1244916093/2000000000)) ∧ ((7826531673/10000000000) ≤ Real.sin (4593/2048) ∧ Real.sin (4593/2048) ≤ (3913265837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-3582711263/5000000000) ≤ Real.cos (4853/2048) ∧ Real.cos (4853/2048) ≤ (-286616901/400000000)) ∧ ((3487718453/5000000000) ≤ Real.sin (4853/2048) ∧ Real.sin (4853/2048) ≤ (6975436907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-1582196199/2000000000) ≤ Real.cos (2543/1024) ∧ Real.cos (2543/1024) ≤ (-3955490497/5000000000)) ∧ ((3058446489/5000000000) ≤ Real.sin (2543/1024) ∧ Real.sin (2543/1024) ≤ (6116892979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2123887573/2500000000) ≤ Real.cos (331/128) ∧ Real.cos (331/128) ≤ (-8495550291/10000000000)) ∧ ((5275000023/10000000000) ≤ Real.sin (331/128) ∧ Real.sin (331/128) ≤ (659375003/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-9303319341/10000000000) ≤ Real.cos (5665/2048) ∧ Real.cos (5665/2048) ≤ (-465165967/500000000)) ∧ ((1833592733/5000000000) ≤ Real.sin (5665/2048) ∧ Real.sin (5665/2048) ≤ (3667185467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-2391713517/2500000000) ≤ Real.cos (5829/2048) ∧ Real.cos (5829/2048) ≤ (-9566854067/10000000000)) ∧ ((291123741/1000000000) ≤ Real.sin (5829/2048) ∧ Real.sin (5829/2048) ≤ (2911237411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-9757457157/10000000000) ≤ Real.cos (2991/1024) ∧ Real.cos (2991/1024) ≤ (-2439364289/2500000000)) ∧ ((2189070541/10000000000) ≤ Real.sin (2991/1024) ∧ Real.sin (2991/1024) ≤ (1094535271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-9885671873/10000000000) ≤ Real.cos (1531/512) ∧ Real.cos (1531/512) ≤ (-154463623/156250000)) ∧ ((1507810207/10000000000) ≤ Real.sin (1531/512) ∧ Real.sin (1531/512) ≤ (47119069/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (341/320) ≤ t) (h4 : t ≤ (2739/2560)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (2739/2560) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388935/524288) := imul_nn (387257/524288) (388935/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (379/512) (839/524288) (by norm_num) hx2
  have hc2 : (7372302401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (739389819/1000000000) := cos_encl2 _ (379/512) (isub (7372302401/10000000000) (739389819/1000000000) (imul_nn (461443473/625000000) (7383105023/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-10793167/10000000000) (10793167/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732786151/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3378212323/5000000000) := sin_encl2 _ (379/512) (iadd (6732786151/10000000000) (3378212323/5000000000) (imul_nn (168615027/250000000) (6744609717/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11814929/10000000000) (11814929/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1282249867/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (206878317/400000000) := imul_nn (1282249867/2500000000) (206878317/400000000) hp2 hc2 (by norm_num)
  have hi2 : (14637751/31250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4726051549/10000000000) := imul_nn (14637751/31250000) (4726051549/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3782249867/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (606878317/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (14637751/31250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4726051549/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1227121/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1232527/1048576) := imul_nn (1227121/1048576) (1232527/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1201/1024) (2703/1048576) (by norm_num) hx3
  have hc3 : (1925734419/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3899008761/10000000000) := cos_encl2 _ (1201/1024) (isub (1925734419/5000000000) (3899008761/10000000000) (imul_nn (3875232361/10000000000) (1937622619/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-23763523/10000000000) (23763523/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (460428689/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2307145871/2500000000) := sin_encl2 _ (1201/1024) (iadd (460428689/500000000) (2307145871/2500000000) (imul_nn (9218563317/10000000000) (9218593947/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9989537/10000000000) (9989537/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2167120863/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2212782273/10000000000) := imul_nn (2167120863/10000000000) (2212782273/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (647677977/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5237445511/10000000000) := imul_nn (647677977/1250000000) (5237445511/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17296120331/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8692370099/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1233188017/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (498174853/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1555739/1048576) := imul_nn (1549029/1048576) (1555739/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (379/256) (3355/1048576) (by norm_num) hx4
  have hc4 : (435089/5000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (933913289/10000000000) := cos_encl2 _ (379/256) (isub (435089/5000000) (933913289/10000000000) (imul_nn (180408667/2000000000) (451023977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6373067/2000000000) (6373067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295223/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2490529637/2500000000) := sin_encl2 _ (379/256) (iadd (9956295223/10000000000) (2490529637/2500000000) (imul_nn (2489795349/2500000000) (79673859/80000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2886173/10000000000) (2886173/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (421179453/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (45695087/1000000000) := imul_nn (421179453/10000000000) (45695087/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4818999079/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4874326973/10000000000) := imul_nn (4818999079/10000000000) (4874326973/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2214662473/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4460422767/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2936900643/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14837824033/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1806113/1048576) := imul_nn (1798367/1048576) (1806113/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (55/32) (3873/1048576) (by norm_num) hx5
  have hc5 : (-1510676999/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143760239/1000000000) := cos_encl2 _ (55/32) (isub (-1510676999/10000000000) (-143760239/1000000000) (imul_py (-1474144723/10000000000) (-737067333/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9133069/2500000000) (9133069/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4942617863/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9896192941/10000000000) := sin_encl2 _ (55/32) (iadd (4942617863/5000000000) (9896192941/10000000000) (imul_nn (9890680599/10000000000) (2472687017/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5444873/10000000000) (5444873/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-131763573/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-77389411/1250000000) := imul_px (-131763573/2000000000) (-77389411/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2128579017/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2157902947/5000000000) := imul_nn (2128579017/5000000000) (2157902947/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17058481919/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (861128789/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18941661249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19153629927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2001867/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2010165/1048576) := imul_nn (2001867/1048576) (2010165/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1959/1024) (4149/1048576) (by norm_num) hx6
  have hc6 : (-3393720131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3319148741/10000000000) := cos_encl2 _ (1959/1024) (isub (-3393720131/10000000000) (-3319148741/10000000000) (imul_py (-1678223787/5000000000) (-1678210649/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37272557/10000000000) (37272557/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9406531879/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (943316717/1000000000) := sin_encl2 _ (1959/1024) (iadd (9406531879/10000000000) (943316717/1000000000) (imul_nn (4709906327/5000000000) (1883977279/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-531231/400000000) (531231/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1347230683/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1299310607/10000000000) := imul_px (-1347230683/10000000000) (-1299310607/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3682271451/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1872377767/5000000000) := imul_nn (3682271451/10000000000) (1872377767/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3927812809/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15923265173/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (226239327/100000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22898385461/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1087007/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1091553/524288) := imul_nn (1087007/524288) (1091553/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4255/2048) (2273/524288) (by norm_num) hx7
  have hc7 : (-122301913/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602027943/1250000000) := cos_encl2 _ (4255/2048) (isub (-122301913/250000000) (-602027943/1250000000) (imul_py (-2427086421/5000000000) (-2427063611/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18951839/5000000000) (18951839/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2180424753/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8763870773/10000000000) := sin_encl2 _ (4255/2048) (iadd (2180424753/2500000000) (8763870773/10000000000) (imul_nn (874274381/1000000000) (349713039/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10522399/5000000000) (10522399/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1793658499/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1739203573/10000000000) := imul_px (-1793658499/10000000000) (-1739203573/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3149523677/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1606617479/5000000000) := imul_nn (3149523677/10000000000) (1606617479/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13917592737/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17730077/12500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25773456377/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26111620419/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1161607/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1166457/524288) := imul_nn (1161607/524288) (1166457/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4547/2048) (2425/524288) (by norm_num) hx8
  have hc8 : (-6084071641/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6010331557/10000000000) := cos_encl2 _ (4547/2048) (isub (-6084071641/10000000000) (-6010331557/10000000000) (imul_py (-6047233943/10000000000) (-1209433851/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18418849/5000000000) (18418849/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3968150053/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7992326091/10000000000) := sin_encl2 _ (4547/2048) (iadd (3968150053/5000000000) (7992326091/10000000000) (imul_nn (7964270501/10000000000) (497772231/625000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5594079/2000000000) (5594079/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-208227817/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2023890849/10000000000) := imul_px (-208227817/1000000000) (-2023890849/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2672432461/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1367689857/5000000000) := imul_nn (2672432461/10000000000) (1367689857/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11835314567/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12160170751/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14222944419/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28847000133/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1232583/524288) := imul_nn (1227577/524288) (1232583/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4805/2048) (2503/524288) (by norm_num) hx9
  have hc9 : (-1758519167/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6965809037/10000000000) := cos_encl2 _ (4805/2048) (isub (-1758519167/2500000000) (-6965809037/10000000000) (imul_py (-6999982739/10000000000) (-3499951483/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34093929/10000000000) (34093929/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7107945391/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587431961/5000000000) := sin_encl2 _ (4805/2048) (iadd (7107945391/10000000000) (3587431961/5000000000) (imul_nn (1785340991/2500000000) (7141445349/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33418573/10000000000) (33418573/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-56639059/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-275673523/1250000000) := imul_px (-56639059/250000000) (-275673523/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (112519441/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1155453829/5000000000) := imul_nn (112519441/500000000) (1155453829/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9569752207/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9954782567/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15348138829/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31157907791/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1286291/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1291629/524288) := imul_nn (1286291/524288) (1291629/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5035/2048) (2669/524288) (by norm_num) hx10
  have hc10 : (-7788351459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7723986011/10000000000) := cos_encl2 _ (5035/2048) (isub (-7788351459/10000000000) (-7723986011/10000000000) (imul_py (-7756218987/10000000000) (-7756118483/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4016559/1250000000) (4016559/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6272411581/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6351462749/10000000000) := sin_encl2 _ (5035/2048) (iadd (6272411581/10000000000) (6351462749/10000000000) (imul_nn (631189627/1000000000) (315598903/500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39484689/10000000000) (39484689/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-59396487/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-7231923/31250000) := imul_px (-59396487/250000000) (-7231923/31250000) hp10 hc10 (by norm_num)
  have hi10 : (1879303147/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (48438309/250000000) := imul_nn (1879303147/10000000000) (48438309/250000000) hp10 hs10 (by norm_num)
  have hS10 : (7193892727/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7640567207/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6515116161/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33095440151/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2679381/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2690475/1048576) := imul_nn (2679381/1048576) (2690475/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1311/512) (5547/1048576) (by norm_num) hx11
  have hc11 : (-2096981927/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8329736951/10000000000) := cos_encl2 _ (1311/512) (isub (-2096981927/2500000000) (-8329736951/10000000000) (imul_py (-835889081/1000000000) (-8358773849/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14518449/5000000000) (14518449/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1361172079/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5533202713/10000000000) := sin_encl2 _ (1311/512) (iadd (1361172079/2500000000) (5533202713/10000000000) (imul_nn (686113389/1250000000) (5488983917/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11054699/2500000000) (11054699/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-609013357/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-593563321/2500000000) := imul_px (-609013357/2500000000) (-593563321/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (48497439/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1606973487/10000000000) := imul_nn (48497439/312500000) (1606973487/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4757839299/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5266313923/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34127498853/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17351206819/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2550870807/10000000000) (-226740779/1000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (7273423193/2000000000) (37128871467/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6699146927/2500000000) (-6529196531/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (140393149/200000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8744677553/10000000000) := iadd (140393149/200000000) (8744677553/10000000000) (iadd (16908122579/5000000000) (34861463677/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2535036251/5000000000) (5634544467/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-8404490803/5000000000) (-4065971543/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (533471829/312500000) (17676708357/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3657250317/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1074485509/2000000000) := isub (3657250317/10000000000) (1074485509/2000000000) (isub (10666979337/5000000000) (22443526073/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (140393149/200000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3657250317/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (33/64) (67/128) (2739/2560) (2436251/8388608) (140393149/200000000) (3657250317/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (2739/2560) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2739/2560) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (777637/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780891/1048576) := imul_nn (777637/1048576) (780891/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (761/1024) (1627/1048576) (by norm_num) hx2
  have hc2 : (3676403129/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7373812411/10000000000) := cos_encl2 _ (761/1024) (isub (3676403129/5000000000) (7373812411/10000000000) (imul_nn (3681652451/5000000000) (7363313767/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-2624661/2500000000) (2624661/2500000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6754777661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6777636057/10000000000) := sin_encl2 _ (761/1024) (iadd (6754777661/10000000000) (6777636057/10000000000) (imul_nn (3383101393/5000000000) (1691552733/2500000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-91401/80000000) (91401/80000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5115435767/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5157908123/10000000000) := imul_nn (5115435767/10000000000) (5157908123/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2349690039/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4740888719/10000000000) := imul_nn (2349690039/5000000000) (4740888719/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15115435767/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15157908123/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2349690039/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4740888719/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1232411/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1232411/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (603/512) (2533/1048576) (by norm_num) hx3
  have hc3 : (951965243/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3852500961/10000000000) := cos_encl2 _ (603/512) (isub (951965243/2500000000) (3852500961/10000000000) (imul_nn (1915087689/5000000000) (766037311/2000000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-11157203/5000000000) (11157203/5000000000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9228126703/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2311664623/2500000000) := sin_encl2 _ (603/512) (iadd (9228126703/10000000000) (2311664623/2500000000) (imul_nn (9237379121/10000000000) (4618703037/5000000000) pt31.2 hd3.1 (by norm_num)) (imul_px (-4626209/5000000000) (4626209/5000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2142583857/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (437277593/2000000000) := imul_nn (2142583857/10000000000) (437277593/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2596212867/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5247703517/10000000000) := imul_nn (2596212867/5000000000) (5247703517/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2157252453/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2168037011/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2472951453/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2497148059/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1555275/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561781/1048576) := imul_nn (1555275/1048576) (1561781/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (761/512) (3253/1048576) (by norm_num) hx4
  have hc4 : (406380723/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174918069/2000000000) := cos_encl2 _ (761/512) (isub (406380723/5000000000) (174918069/2000000000) (imul_nn (168734773/2000000000) (421838963/5000000000) pt32.1 hd4.1 (by norm_num)) (imul_px (-30912419/10000000000) (30912419/10000000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (398467261/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4983482083/5000000000) := sin_encl2 _ (761/512) (iadd (398467261/400000000) (4983482083/5000000000) (imul_nn (996429887/1000000000) (9964346821/10000000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-523469/2000000000) (523469/2000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (393388963/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (427924973/10000000000) := imul_nn (393388963/10000000000) (427924973/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1205401533/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2438348933/5000000000) := imul_nn (1205401533/2500000000) (2438348933/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17651408587/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17772221061/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1839176493/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7432645051/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1805619/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813197/1048576) := imul_nn (1805619/1048576) (1813197/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1767/1024) (3789/1048576) (by norm_num) hx5
  have hc5 : (-788712491/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1506009529/10000000000) := cos_encl2 _ (1767/1024) (isub (-788712491/5000000000) (-1506009529/10000000000) (imul_py (-1541722289/10000000000) (-770856111/5000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-35702693/10000000000) (35702693/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9874804411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (494300543/500000000) := sin_encl2 _ (1767/1024) (iadd (9874804411/10000000000) (494300543/500000000) (imul_nn (4940187691/5000000000) (9880439889/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-5570971/10000000000) (5570971/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-343963587/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-81071923/1250000000) := imul_px (-343963587/5000000000) (-81071923/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2126332851/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (431136541/1000000000) := imul_nn (2126332851/5000000000) (431136541/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (16963481413/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17123645677/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9483038823/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2397081939/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (502541/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (504563/262144) := imul_nn (502541/262144) (504563/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1967/1024) (1011/262144) (by norm_num) hx6
  have hc6 : (-3466164309/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-678736939/2000000000) := cos_encl2 _ (1967/1024) (isub (-3466164309/10000000000) (-678736939/2000000000) (imul_py (-3429937257/10000000000) (-3429911747/10000000000) pt34.1 hd6.1 (by norm_num)) (imul_px (-9056763/2500000000) (9056763/2500000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9380078987/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2351651261/2500000000) := sin_encl2 _ (1967/1024) (iadd (9380078987/10000000000) (2351651261/2500000000) (imul_nn (4696653543/5000000000) (1878675389/2000000000) pt34.2 hd6.1 (by norm_num)) (imul_nx (-13228099/10000000000) (13228099/10000000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-687994697/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-166061047/1250000000) := imul_px (-687994697/5000000000) (-166061047/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3671916229/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3734210967/10000000000) := imul_nn (3671916229/10000000000) (3734210967/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15587492019/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15795157301/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (181103951/80000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22910866479/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1091327/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095937/524288) := imul_nn (1091327/524288) (1095937/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (267/128) (2305/524288) (by norm_num) hx7
  have hc7 : (-496483589/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-244413531/500000000) := cos_encl2 _ (267/128) (isub (-496483589/1000000000) (-244413531/500000000) (imul_py (-2463288531/5000000000) (-615816181/1250000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-9564707/2500000000) (9564707/2500000000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8680488313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2180972801/2500000000) := sin_encl2 _ (267/128) (iadd (8680488313/10000000000) (2180972801/2500000000) (imul_nn (8702147707/10000000000) (870223181/1000000000) pt35.2 hd7.1 (by norm_num)) (imul_nx (-10829697/5000000000) (10829697/5000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-455083851/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-441305187/2500000000) := imul_px (-455083851/2500000000) (-441305187/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (626928387/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3198576623/10000000000) := imul_nn (626928387/2000000000) (3198576623/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2753431323/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14029936553/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2577263581/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13054721551/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2332913/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342671/1048576) := imul_nn (2332913/1048576) (2342671/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2283/1024) (4879/1048576) (by norm_num) hx8
  have hc8 : (-6157656041/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6083999119/10000000000) := cos_encl2 _ (2283/1024) (isub (-6157656041/10000000000) (-6083999119/10000000000) (imul_py (-612086071/1000000000) (-122415889/200000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-36795331/10000000000) (36795331/10000000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7879345663/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3968195859/5000000000) := sin_encl2 _ (2283/1024) (iadd (7879345663/10000000000) (3968195859/5000000000) (imul_nn (247119559/312500000) (7907911493/10000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-1139209/400000000) (1139209/400000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2107462487/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1024348659/5000000000) := imul_px (-2107462487/10000000000) (-1024348659/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (265325389/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (679059033/2500000000) := imul_nn (265325389/1000000000) (679059033/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (728730883/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2396247847/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (284258897/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14412839617/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1232411/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237477/524288) := imul_nn (1232411/524288) (1237477/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (603/256) (2533/524288) (by norm_num) hx9
  have hc9 : (-7100121527/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-878958049/1250000000) := cos_encl2 _ (603/256) (isub (-7100121527/10000000000) (-878958049/1250000000) (imul_py (-7065934193/10000000000) (-3532925863/5000000000) pt37.1 hd9.1 (by norm_num)) (imul_px (-17093667/5000000000) (17093667/5000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3520988687/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (222197983/312500000) := sin_encl2 _ (603/256) (iadd (3520988687/5000000000) (222197983/312500000) (imul_nn (3538057561/5000000000) (1769049427/2500000000) pt37.2 hd9.1 (by norm_num)) (imul_nx (-8534437/2500000000) (8534437/2500000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2286834341/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-69569941/312500000) := imul_px (-2286834341/10000000000) (-69569941/312500000) hp9 hc9 (by norm_num)
  have hi9 : (1114751611/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2290124083/10000000000) := imul_nn (1114751611/5000000000) (2290124083/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9372859787/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9755001123/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15327696461/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31115803317/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2583257/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2594087/1048576) := imul_nn (2583257/1048576) (2594087/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (79/32) (5415/1048576) (by norm_num) hx10
  have hc10 : (-3926358047/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1947061173/2500000000) := cos_encl2 _ (79/32) (isub (-3926358047/5000000000) (-1947061173/2500000000) (imul_py (-3910266267/5000000000) (-1955107063/2500000000) pt38.1 hd10.1 (by norm_num)) (imul_px (-804589/250000000) (804589/250000000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (386977913/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3136251231/5000000000) := sin_encl2 _ (79/32) (iadd (386977913/625000000) (3136251231/5000000000) (imul_nn (779004123/1250000000) (3116058043/5000000000) pt38.2 hd10.1 (by norm_num)) (imul_nx (-5048297/1250000000) (5048297/1250000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2395494101/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-291683521/1250000000) := imul_px (-2395494101/10000000000) (-291683521/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (92755241/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1913445293/10000000000) := imul_nn (92755241/500000000) (1913445293/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3488682843/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1484306591/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16255248871/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3302924861/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2690185/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2701175/1048576) := imul_nn (2690185/1048576) (2701175/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5265/2048) (5495/1048576) (by norm_num) hx11
  have hc11 : (-422152397/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8386304347/10000000000) := cos_encl2 _ (5265/2048) (isub (-422152397/500000000) (-8386304347/10000000000) (imul_py (-2103683479/2500000000) (-8414618371/10000000000) pt39.1 hd11.1 (by norm_num)) (imul_px (-3539253/1250000000) (3539253/1250000000) pt39.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2679407237/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (680885311/1250000000) := sin_encl2 _ (5265/2048) (iadd (2679407237/5000000000) (680885311/1250000000) (imul_nn (2701455693/5000000000) (675373197/1250000000) pt39.2 hd11.1 (by norm_num)) (imul_nx (-2756057/625000000) (2756057/625000000) pt39.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-613015413/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2390376881/10000000000) := imul_px (-613015413/2500000000) (-2390376881/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (305488227/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (98872633/625000000) := imul_nn (305488227/2000000000) (98872633/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2262652017/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2515578037/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34037938877/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17305605369/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (1393901/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1399571/524288) := imul_nn (1393901/524288) (1399571/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (341/128) (2835/524288) (by norm_num) hx12
  have hc12 : (-4453089401/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8856346153/10000000000) := cos_encl2 _ (341/128) (isub (-4453089401/5000000000) (-8856346153/10000000000) (imul_py (-8881327399/10000000000) (-2220299389/2500000000) pt40.1 hd12.1 (by norm_num)) (imul_px (-24851403/10000000000) (24851403/10000000000) pt40.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4547778791/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (232194729/500000000) := sin_encl2 _ (341/128) (iadd (4547778791/10000000000) (232194729/500000000) (imul_nn (459580309/1000000000) (4595870281/10000000000) pt40.2 hd12.1 (by norm_num)) (imul_nx (-48024299/10000000000) (48024299/10000000000) pt40.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-618270869/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-241196159/1000000000) := imul_px (-618270869/2500000000) (-241196159/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (1238554543/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (644762429/5000000000) := imul_nn (1238554543/10000000000) (644762429/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1026110279/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (654798621/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1763824671/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8975183899/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1268672329/10000000000) (-978011359/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (37743091983/10000000000) (38565243317/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1854812607/625000000) (-723588477/250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3398708971/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4321846439/5000000000) := iadd (3398708971/5000000000) (4321846439/5000000000) (iadd (18237209827/5000000000) (18793615979/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2195715667/10000000000) (112543513/400000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3477883761/2000000000) (-3362290779/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (3715663629/2500000000) (1934287287/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1766435633/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2670176057/5000000000) := isub (1766435633/5000000000) (2670176057/5000000000) (isub (9503584781/5000000000) (2020300663/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3398708971/5000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1766435633/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (33/64) (67/128) (275/256) (4658727/16777216) (3398708971/5000000000) (1766435633/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390471/524288) := imul_nn (387257/524288) (390471/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1519/2048) (1607/524288) (by norm_num) hx2
  have hc2 : (229764893/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393923399/10000000000) := cos_encl2 _ (1519/2048) (isub (229764893/312500000) (7393923399/10000000000) (imul_nn (7373182669/10000000000) (3686608653/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-20706093/10000000000) (20706093/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (168319653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6778017289/10000000000) := sin_encl2 _ (1519/2048) (iadd (168319653/250000000) (6778017289/10000000000) (imul_nn (6755385837/10000000000) (1688854393/2500000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-22599717/10000000000) (22599717/10000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1271895349/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5144043661/10000000000) := imul_nn (1271895349/2500000000) (5144043661/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (36396747/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1178887547/2500000000) := imul_nn (36396747/78125000) (1178887547/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3771895349/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15144043661/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (36396747/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1178887547/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1227291/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1227291/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2407/2048) (5093/1048576) (by norm_num) hx3
  have hc3 : (1903930409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (974387123/2500000000) := cos_encl2 _ (2407/2048) (isub (1903930409/5000000000) (974387123/2500000000) (imul_nn (963170483/2500000000) (1926363689/5000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-22410557/5000000000) (22410557/5000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (230230143/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9246740453/10000000000) := sin_encl2 _ (2407/2048) (iadd (230230143/250000000) (9246740453/10000000000) (imul_nn (9227918661/10000000000) (1153503439/1250000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-18712941/10000000000) (18712941/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2124272819/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2193049843/10000000000) := imul_nn (2124272819/10000000000) (2193049843/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (321093429/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2601450981/5000000000) := imul_nn (321093429/625000000) (2601450981/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3442370843/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (135446043/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (122453481/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (198369043/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561883/1048576) := imul_nn (1549029/1048576) (1561883/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1519/1024) (6427/1048576) (by norm_num) hx4
  have hc4 : (40589579/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (186785079/2000000000) := cos_encl2 _ (1519/1024) (isub (40589579/500000000) (186785079/2000000000) (imul_nn (872850289/10000000000) (436433343/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-61058709/10000000000) (61058709/10000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295193/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9967182381/10000000000) := sin_encl2 _ (1519/1024) (iadd (9956295193/10000000000) (9967182381/10000000000) (imul_nn (398465809/400000000) (9961832349/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-334377/625000000) (334377/625000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (388687017/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (226017223/5000000000) := imul_nn (388687017/10000000000) (226017223/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2383544481/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4824271601/10000000000) := imul_nn (2383544481/5000000000) (4824271601/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1100033827/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (355782559/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7281683721/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14742723751/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813281/1048576) := imul_nn (1798367/1048576) (1813281/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3527/2048) (7457/1048576) (by norm_num) hx5
  have hc5 : (-315648923/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-35940047/250000000) := cos_encl2 _ (3527/2048) (isub (-315648923/2000000000) (-35940047/250000000) (imul_py (-753971157/5000000000) (-1507904181/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-70302301/10000000000) (70302301/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1974935587/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (989637553/1000000000) := sin_encl2 _ (3527/2048) (iadd (1974935587/2000000000) (989637553/1000000000) (imul_nn (4942700871/5000000000) (9885651723/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-10723807/10000000000) (10723807/10000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-679684489/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-305689589/5000000000) := imul_px (-679684489/10000000000) (-305689589/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4199474533/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (133186201/312500000) := imul_nn (4199474533/10000000000) (133186201/312500000) hp5 hs5 (by norm_num)
  have hS5 : (16920856743/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4294437193/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (750513679/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19004682183/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (1000993/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1009119/524288) := imul_nn (1000993/524288) (1009119/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1963/1024) (4063/524288) (by norm_num) hx6
  have hc6 : (-1733058047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1660109311/5000000000) := cos_encl2 _ (1963/1024) (isub (-1733058047/5000000000) (-1660109311/5000000000) (imul_py (-13254759/39062500) (-848279103/2500000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-7289779/1000000000) (7289779/1000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1172515629/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4716499689/5000000000) := sin_encl2 _ (1963/1024) (iadd (1172515629/1250000000) (4716499689/5000000000) (imul_nn (9406420973/10000000000) (9406703437/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-26295941/10000000000) (26295941/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1356843333/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-40051953/312500000) := imul_px (-1356843333/10000000000) (-40051953/312500000) hp6 hc6 (by norm_num)
  have hi6 : (3620892427/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (923158801/2500000000) := imul_nn (3620892427/10000000000) (923158801/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1556401341/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3974021569/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11191867201/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22697317387/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (1087169/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095999/524288) := imul_nn (1087169/524288) (1095999/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (533/256) (4415/524288) (by norm_num) hx7
  have hc7 : (-198639559/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4818930491/10000000000) := cos_encl2 _ (533/256) (isub (-198639559/400000000) (-4818930491/10000000000) (imul_py (-4892546469/10000000000) (-4892372997/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-36721253/5000000000) (36721253/5000000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (108498759/125000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8762609671/10000000000) := sin_encl2 _ (533/256) (iadd (108498759/125000000) (8762609671/10000000000) (imul_nn (8721100581/10000000000) (872140981/1000000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-41199861/10000000000) (41199861/10000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-89664369/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1713926197/10000000000) := imul_px (-89664369/500000000) (-1713926197/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1543569601/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1582149841/5000000000) := imul_nn (1543569601/5000000000) (1582149841/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1377072603/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14182160079/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6367718401/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25861617069/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8 : (2323061/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342283/1048576) := imul_nn (2323061/1048576) (2342283/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1139/512) (9611/1048576) (by norm_num) hx8
  have hc8 : (-615493017/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6009164439/10000000000) := cos_encl2 _ (1139/512) (isub (-615493017/1000000000) (-6009164439/10000000000) (imul_py (-760271881/1250000000) (-6081919561/10000000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-36377561/5000000000) (36377561/5000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7881622909/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7993451901/10000000000) := sin_encl2 _ (1139/512) (iadd (7881622909/10000000000) (7993451901/10000000000) (imul_nn (793737069/1000000000) (198442603/250000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-55747781/10000000000) (55747781/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1036292071/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-124430649/625000000) := imul_px (-1036292071/5000000000) (-124430649/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1305626383/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (21028749/78125000) := imul_nn (1305626383/5000000000) (21028749/78125000) hp8 hs8 (by norm_num)
  have hS8 : (182783467/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2438253939/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2808212637/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28553296941/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237703/524288) := imul_nn (1227577/524288) (1237703/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4815/2048) (5063/524288) (by norm_num) hx9
  have hc9 : (-710340287/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-217681503/312500000) := cos_encl2 _ (4815/2048) (isub (-710340287/1000000000) (-217681503/312500000) (imul_py (-1758692373/2500000000) (-3517220737/5000000000) pt64.1 hd9.1 (by norm_num)) (imul_px (-34316689/5000000000) (34316689/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1407783049/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587557429/5000000000) := sin_encl2 _ (4815/2048) (iadd (1407783049/2000000000) (3587557429/5000000000) (imul_nn (3553424677/5000000000) (7107180749/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_nx (-67934109/10000000000) (67934109/10000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2248952767/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2167853471/10000000000) := imul_px (-2248952767/10000000000) (-2167853471/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1095302701/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1135828469/5000000000) := imul_nn (1095302701/5000000000) (1135828469/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9449189121/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (313231757/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7568182943/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30824953879/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10 : (80389/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (81051/32768) := imul_nn (80389/32768) (81051/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5045/2048) (331/32768) (by norm_num) hx10
  have hc10 : (-245322581/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1930793337/2500000000) := cos_encl2 _ (5045/2048) (isub (-245322581/312500000) (-1930793337/2500000000) (imul_py (-7786946609/10000000000) (-7786549331/10000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-63375983/10000000000) (63375983/10000000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1548763071/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (635268923/1000000000) := sin_encl2 _ (5045/2048) (iadd (1548763071/2500000000) (635268923/1000000000) (imul_nn (6273710711/10000000000) (6274030803/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_nx (-78658427/10000000000) (78658427/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-94082797/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2272717853/10000000000) := imul_px (-94082797/400000000) (-2272717853/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1823033783/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (23791967/125000000) := imul_nn (1823033783/10000000000) (23791967/125000000) hp10 hs10 (by norm_num)
  have hS10 : (1774279799/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7750698371/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6419153111/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32728311239/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11 : (1339553/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1350495/524288) := imul_nn (1339553/524288) (1350495/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2627/1024) (5471/524288) (by norm_num) hx11
  have hc11 : (-8442444269/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2082071161/2500000000) := cos_encl2 _ (2627/1024) (isub (-8442444269/10000000000) (-2082071161/2500000000) (imul_py (-8385592737/10000000000) (-524071011/625000000) pt70.1 hd11.1 (by norm_num)) (imul_px (-14212883/2500000000) (14212883/2500000000) pt70.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2680151293/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1107121657/2000000000) := sin_encl2 _ (2627/1024) (iadd (2680151293/5000000000) (1107121657/2000000000) (imul_nn (2723903561/5000000000) (5448103749/10000000000) pt70.2 hd11.1 (by norm_num)) (imul_nx (-10938067/1250000000) (10938067/1250000000) pt70.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-75199411/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2329782937/10000000000) := imul_px (-75199411/312500000) (-2329782937/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1499509447/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (98614683/625000000) := imul_nn (1499509447/10000000000) (98614683/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1172684511/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2710457717/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16797637501/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34306146167/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12 : (1388303/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1399537/524288) := imul_nn (1388303/524288) (1399537/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5445/2048) (5617/524288) (by norm_num) hx12
  have hc12 : (-2226565781/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4403128859/5000000000) := cos_encl2 _ (5445/2048) (isub (-2226565781/2500000000) (-4403128859/5000000000) (imul_py (-8856514561/10000000000) (-8856006281/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-49748563/10000000000) (49748563/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2274177377/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1184597789/2500000000) := sin_encl2 _ (5445/2048) (iadd (2274177377/5000000000) (1184597789/2500000000) (imul_nn (1160809927/2500000000) (2321753101/5000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-47442477/5000000000) (47442477/5000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-242555877/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2352210017/10000000000) := imul_px (-242555877/1000000000) (-2352210017/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1214895811/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (25809357/200000000) := imul_nn (1214895811/10000000000) (25809357/200000000) hp12 hs12 (by norm_num)
  have hS12 : (1132589637/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3068705417/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34810170813/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35596614017/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13 : (2865721/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2889159/1048576) := imul_nn (2865721/1048576) (2889159/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1405/512) (11719/1048576) (by norm_num) hx13
  have hc13 : (-9263761693/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4588333529/5000000000) := cos_encl2 _ (1405/512) (isub (-9263761693/10000000000) (-4588333529/5000000000) (imul_py (-9220502299/10000000000) (-2304981613/2500000000) pt76.1 hd13.1 (by norm_num)) (imul_px (-21629697/5000000000) (21629697/5000000000) pt76.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1883705679/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3973751779/10000000000) := sin_encl2 _ (1405/512) (iadd (1883705679/5000000000) (3973751779/10000000000) (imul_nn (38704607/100000000) (3870702437/10000000000) pt76.2 hd13.1 (by norm_num)) (imul_nx (-51524671/5000000000) (51524671/5000000000) pt76.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-151212591/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-234910463/1000000000) := imul_px (-151212591/625000000) (-234910463/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (192881433/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (518909119/5000000000) := imul_nn (192881433/2000000000) (518909119/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-77111091/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (719600787/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17887288989/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7326886451/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-342934751/10000000000) (73496509/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38122284657/10000000000) (4919174253/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-1965763683/625000000) (-3053836019/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3163565489/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8888530343/10000000000) := iadd (3163565489/5000000000) (8888530343/10000000000) (iadd (18889674953/5000000000) (39426890533/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4141709/250000000) (386504329/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-8729298311/5000000000) (-16769333427/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (2507458629/2000000000) (6745818547/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3112027973/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1138862427/2000000000) := isub (3112027973/10000000000) (1138862427/2000000000) (isub (16603665067/10000000000) (113947533/62500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3163565489/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3112027973/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (67/128) (17/32) (275/256) (2190839/8388608) (3163565489/5000000000) (3112027973/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (275/256) ≤ t) (h4 : t ≤ (2761/2560)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (2761/2560) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (97595/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (97989/131072) := imul_nn (97595/131072) (97989/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (191/256) (197/131072) (by norm_num) hx2
  have hc2 : (1833312271/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1838415311/2500000000) := cos_encl2 _ (191/256) (isub (1833312271/2500000000) (1838415311/2500000000) (imul_nn (917931377/1250000000) (458966207/625000000) pt79.1 hd2.1 (by norm_num)) (imul_px (-2550483/2500000000) (2550483/2500000000) pt79.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1694177313/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (849848903/1250000000) := sin_encl2 _ (191/256) (iadd (1694177313/2500000000) (849848903/1250000000) (imul_nn (1696936601/2500000000) (848469259/1250000000) pt79.2 hd2.1 (by norm_num)) (imul_px (-344911/312500000) (344911/312500000) pt79.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2550914803/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5143812583/10000000000) := imul_nn (2550914803/5000000000) (5143812583/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4714638149/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4755686547/10000000000) := imul_nn (4714638149/10000000000) (4755686547/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7550914803/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15143812583/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4714638149/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4755686547/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (310663/262144) := imul_nn (309369/262144) (310663/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1211/1024) (647/262144) (by norm_num) hx3
  have hc3 : (3762180209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807881367/10000000000) := cos_encl2 _ (1211/1024) (isub (3762180209/10000000000) (3807881367/10000000000) (imul_nn (3785025023/10000000000) (3785036553/10000000000) pt80.1 hd3.1 (by norm_num)) (imul_px (-11422407/5000000000) (11422407/5000000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9246627887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1158167481/1250000000) := sin_encl2 _ (1211/1024) (iadd (9246627887/10000000000) (1158167481/1250000000) (imul_nn (9255969771/10000000000) (2313999491/2500000000) pt80.2 hd3.1 (by norm_num)) (imul_px (-2335471/2500000000) (2335471/2500000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (423376097/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2161065261/10000000000) := imul_nn (423376097/2000000000) (2161065261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5202835867/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5258305641/10000000000) := imul_nn (5202835867/10000000000) (5258305641/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17218710091/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4326219461/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (309921063/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2503498047/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1561521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567823/1048576) := imul_nn (1561521/1048576) (1567823/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (191/128) (3151/1048576) (by norm_num) hx4
  have hc4 : (377658953/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (815236413/10000000000) := cos_encl2 _ (191/128) (isub (377658953/5000000000) (815236413/10000000000) (imul_nn (392637693/5000000000) (785278933/10000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-748937/250000000) (748937/250000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (996671437/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994295791/2000000000) := sin_encl2 _ (191/128) (iadd (996671437/1000000000) (1994295791/2000000000) (imul_nn (2492268539/2500000000) (9969119169/10000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-1179893/5000000000) (1179893/5000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (91396353/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (199441957/5000000000) := imul_nn (91396353/2500000000) (199441957/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (964808421/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (487890689/1000000000) := imul_nn (964808421/2000000000) (487890689/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17584295503/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8851880879/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14741516121/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7446449539/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (910141/524288) := imul_nn (906435/524288) (910141/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (887/512) (1853/524288) (by norm_num) hx5
  have hc5 : (-1644110353/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314867043/2000000000) := cos_encl2 _ (887/512) (isub (-1644110353/10000000000) (-314867043/2000000000) (imul_py (-160922781/1000000000) (-804608879/5000000000) pt82.1 hd5.1 (by norm_num)) (imul_px (-34882543/10000000000) (34882543/10000000000) pt82.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (154123763/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (123441969/125000000) := sin_encl2 _ (887/512) (iadd (154123763/156250000) (123441969/125000000) (imul_nn (4934804177/5000000000) (4934834999/5000000000) pt82.2 hd5.1 (by norm_num)) (imul_nx (-2843761/5000000000) (2843761/5000000000) pt82.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-717009177/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-678000403/10000000000) := imul_px (-717009177/10000000000) (-678000403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (21239893/50000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4306719407/10000000000) := imul_nn (21239893/50000000) (4306719407/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8433643163/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3405152271/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18989494721/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3839923697/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2026563/1048576) := imul_nn (2018237/1048576) (2026563/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1975/1024) (4163/1048576) (by norm_num) hx6
  have hc6 : (-3540403153/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466004427/10000000000) := cos_encl2 _ (1975/1024) (isub (-3540403153/10000000000) (-3466004427/10000000000) (imul_py (-700643519/2000000000) (-700637997/2000000000) pt83.1 hd6.1 (by norm_num)) (imul_px (-18592779/5000000000) (18592779/5000000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9352312067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9380202457/10000000000) := sin_encl2 _ (1975/1024) (iadd (9352312067/10000000000) (9380202457/10000000000) (imul_nn (9366220353/10000000000) (9366294171/10000000000) pt83.2 hd6.1 (by norm_num)) (imul_nx (-6954143/5000000000) (6954143/5000000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-351365137/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-678399293/5000000000) := imul_px (-351365137/2500000000) (-678399293/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1830523309/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3723729733/10000000000) := imul_nn (1830523309/5000000000) (3723729733/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7730912889/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15668962769/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22650541339/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11461674109/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2191873/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2201087/1048576) := imul_nn (2191873/1048576) (2201087/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2145/1024) (4607/1048576) (by norm_num) hx7
  have hc7 : (-504091247/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-620597469/1250000000) := cos_encl2 _ (2145/1024) (isub (-504091247/1000000000) (-620597469/1250000000) (imul_py (-1000574051/2000000000) (-5002821967/10000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-7608443/2000000000) (7608443/2000000000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8636532191/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8680576761/10000000000) := sin_encl2 _ (2145/1024) (iadd (8636532191/10000000000) (8680576761/10000000000) (imul_nn (865851269/1000000000) (4329298131/5000000000) pt84.2 hd7.1 (by norm_num)) (imul_nx (-21980499/10000000000) (21980499/10000000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-36964571/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-112053077/625000000) := imul_px (-36964571/200000000) (-112053077/625000000) hp7 hc7 (by norm_num)
  have hi7 : (194923049/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (795673893/2500000000) := imul_nn (194923049/625000000) (795673893/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3403399307/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13876113537/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25769310123/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2610604379/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1171141/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1175867/524288) := imul_nn (1171141/524288) (1175867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (573/256) (2363/524288) (by norm_num) hx8
  have hc8 : (-3112762083/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154666029/10000000000) := cos_encl2 _ (573/256) (isub (-3112762083/5000000000) (-6154666029/10000000000) (imul_py (-3095063267/5000000000) (-6190063661/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_px (-34568/9765625) (34568/9765625) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3912915527/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7881709429/10000000000) := sin_encl2 _ (573/256) (iadd (3912915527/5000000000) (7881709429/10000000000) (imul_nn (1963432589/2500000000) (7853810127/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-13949651/5000000000) (13949651/5000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-426138081/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2072493361/10000000000) := imul_px (-426138081/2000000000) (-2072493361/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2635233631/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2697521077/10000000000) := imul_nn (2635233631/10000000000) (2697521077/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11482906823/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (737726261/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14202271877/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28803564867/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2474953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2485303/1048576) := imul_nn (2474953/1048576) (2485303/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1211/512) (5175/1048576) (by norm_num) hx9
  have hc9 : (-7169280359/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-710003207/1000000000) := cos_encl2 _ (1211/512) (isub (-7169280359/10000000000) (-710003207/1000000000) (imul_py (-356734983/500000000) (-7134612769/10000000000) pt86.1 hd9.1 (by norm_num)) (imul_px (-34580699/10000000000) (34580699/10000000000) pt86.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6971561159/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1408413951/2000000000) := sin_encl2 _ (1211/512) (iadd (6971561159/10000000000) (1408413951/2000000000) (imul_nn (700677279/1000000000) (1751714531/2500000000) pt86.2 hd9.1 (by norm_num)) (imul_nx (-35211631/10000000000) (35211631/10000000000) pt86.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2309109283/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2247883447/10000000000) := imul_px (-2309109283/10000000000) (-2247883447/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (551802329/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (567034201/2500000000) := imul_nn (551802329/2500000000) (567034201/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (458689877/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9555736729/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3061175307/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31071701671/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2604193/1048576) := imul_nn (2593631/1048576) (2604193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1269/512) (5281/1048576) (by norm_num) hx10
  have hc10 : (-7912020181/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7849918199/10000000000) := cos_encl2 _ (1269/512) (isub (-7912020181/10000000000) (-7849918199/10000000000) (imul_py (-3940509583/5000000000) (-3940459607/5000000000) pt87.1 hd10.1 (by norm_num)) (imul_px (-6200203/2000000000) (6200203/2000000000) pt87.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (764459759/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097569673/5000000000) := sin_encl2 _ (1269/512) (iadd (764459759/1250000000) (3097569673/5000000000) (imul_nn (246214787/400000000) (6155447743/10000000000) pt87.2 hd10.1 (by norm_num)) (imul_nx (-39691603/10000000000) (39691603/10000000000) pt87.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2413584987/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2351946423/10000000000) := imul_px (-2413584987/10000000000) (-2351946423/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1832343573/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1889845447/10000000000) := imul_nn (1832343573/10000000000) (1889845447/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6760212553/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3601895153/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32444096643/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16480773559/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2700989/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2711875/1048576) := imul_nn (2700989/1048576) (2711875/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2643/1024) (5443/1048576) (by norm_num) hx11
  have hc11 : (-4248644507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8441981443/10000000000) := cos_encl2 _ (2643/1024) (isub (-4248644507/5000000000) (-8441981443/10000000000) (imul_py (-8469692283/10000000000) (-4234789087/5000000000) pt88.1 hd11.1 (by norm_num)) (imul_px (-27596731/10000000000) (27596731/10000000000) pt88.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (659047829/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5360384053/10000000000) := sin_encl2 _ (2643/1024) (iadd (659047829/1250000000) (5360384053/10000000000) (imul_nn (5316347529/10000000000) (1329104789/2500000000) pt88.2 hd11.1 (by norm_num)) (imul_nx (-43964897/10000000000) (43964897/10000000000) pt88.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-616953637/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1203123357/5000000000) := imul_px (-616953637/2500000000) (-1203123357/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1502805173/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1556782843/10000000000) := imul_nn (1502805173/10000000000) (1556782843/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (858479601/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (599692949/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4243362727/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34518329961/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1405237/524288) := imul_nn (1399499/524288) (1405237/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2739/1024) (2869/524288) (by norm_num) hx12
  have hc12 : (-8954809657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905424087/10000000000) := cos_encl2 _ (2739/1024) (isub (-8954809657/10000000000) (-8905424087/10000000000) (imul_py (-4465091863/5000000000) (-4465025009/5000000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-24625931/10000000000) (24625931/10000000000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4451267083/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549069667/10000000000) := sin_encl2 _ (2739/1024) (iadd (4451267083/10000000000) (4549069667/10000000000) (imul_nn (900026937/2000000000) (900040413/2000000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-24433801/5000000000) (24433801/5000000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1243293689/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2425327609/10000000000) := imul_px (-1243293689/5000000000) (-2425327609/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (30306757/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (315798427/2500000000) := imul_nn (30306757/250000000) (315798427/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (1805810627/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2372215983/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34335129/9765625) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35781523669/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1149042117/10000000000) (-430290813/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (377686419/100000000) (9647733091/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3729881067/1250000000) (-7275982827/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6780551247/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (862641943/1000000000) := iadd (6780551247/10000000000) (862641943/1000000000) (iadd (36619599783/10000000000) (18865175369/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (969917817/5000000000) (639618001/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2166459441/1250000000) (-2094442869/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (90920271/62500000) (947395281/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (353705409/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1335726043/2500000000) := isub (353705409/1000000000) (1335726043/2500000000) (isub (9347689293/5000000000) (4972536883/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6780551247/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (353705409/1000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (33/64) (67/128) (2761/2560) (4658727/16777216) (6780551247/10000000000) (353705409/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (2761/2560) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2761/2560) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (12247/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12247/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (25/16384) (by norm_num) hx2
  have hc2 : (3656571613/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7333931903/10000000000) := cos_encl2 _ (767/1024) (isub (3656571613/5000000000) (7333931903/10000000000) (imul_nn (7323533301/10000000000) (1830885457/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-415603/400000000) (415603/400000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3399028093/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (682041379/1000000000) := sin_encl2 _ (767/1024) (iadd (3399028093/5000000000) (682041379/1000000000) (imul_nn (425576939/625000000) (851154869/1250000000) pt90.2 hd2.1 (by norm_num)) (imul_px (-5587419/5000000000) (5587419/5000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2543920859/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2565006053/5000000000) := imul_nn (2543920859/5000000000) (2565006053/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1182372367/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1192702829/2500000000) := imul_nn (1182372367/2500000000) (1192702829/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7543920859/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7565006053/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1182372367/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1192702829/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt91.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2093367143/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2138570453/10000000000) := imul_nn (2093367143/10000000000) (2138570453/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2605982361/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2633937431/5000000000) := imul_nn (2605982361/5000000000) (2633937431/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17181208861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17268582559/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (994145419/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5019343089/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1567617/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1567617/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (3199/1048576) (by norm_num) hx4
  have hc4 : (2785689/40000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (378640163/5000000000) := cos_encl2 _ (767/512) (isub (2785689/40000000) (378640163/5000000000) (imul_nn (181712399/2500000000) (36342649/500000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-15213673/5000000000) (15213673/5000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4985642677/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975766743/10000000000) := sin_encl2 _ (767/512) (iadd (4985642677/5000000000) (9975766743/10000000000) (imul_nn (9973502841/10000000000) (1246693657/1250000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-2217487/10000000000) (2217487/10000000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (168539507/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (185263401/5000000000) := imul_nn (168539507/5000000000) (185263401/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1206563633/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2440502423/5000000000) := imul_nn (1206563633/2500000000) (2440502423/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (140146303/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17639109361/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7383854361/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (932480689/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (910057/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (910057/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1781/1024) (1815/524288) (by norm_num) hx5
  have hc5 : (-1710786449/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1642519767/10000000000) := cos_encl2 _ (1781/1024) (isub (-1710786449/10000000000) (-1642519767/10000000000) (imul_py (-419164533/2500000000) (-419162021/2500000000) pt93.1 hd5.1 (by norm_num)) (imul_px (-34128317/10000000000) (34128317/10000000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1970515101/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4932121609/5000000000) := sin_encl2 _ (1781/1024) (iadd (1970515101/2000000000) (4932121609/5000000000) (imul_nn (616148739/625000000) (9858438899/10000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-5804319/10000000000) (5804319/10000000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-23315223/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-707364641/10000000000) := imul_px (-23315223/312500000) (-707364641/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4243092641/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2150936187/5000000000) := imul_nn (4243092641/10000000000) (2150936187/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16772200739/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (211646809/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19010801363/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9610781699/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1013155/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1017437/524288) := imul_nn (1013155/524288) (1017437/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1983/1024) (2141/524288) (by norm_num) hx6
  have hc6 : (-3614419697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-442264839/1250000000) := cos_encl2 _ (1983/1024) (isub (-3614419697/10000000000) (-442264839/1250000000) (imul_py (-715256823/2000000000) (-1788127147/5000000000) pt94.1 hd6.1 (by norm_num)) (imul_px (-19067791/5000000000) (19067791/5000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4661978813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9353243961/10000000000) := sin_encl2 _ (1983/1024) (iadd (4661978813/5000000000) (9353243961/10000000000) (imul_nn (466928093/500000000) (9338639727/10000000000) pt94.2 hd6.1 (by norm_num)) (imul_nx (-7302117/5000000000) (7302117/5000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-717421727/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1385028371/10000000000) := imul_px (-717421727/5000000000) (-1385028371/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1824973509/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (742605563/2000000000) := imul_nn (1824973509/5000000000) (742605563/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3067471457/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15546716349/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22660748381/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22934591213/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (34385/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (34527/16384) := imul_nn (34385/16384) (34527/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4307/2048) (71/16384) (by norm_num) hx7
  have hc7 : (-511191093/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2518590897/5000000000) := cos_encl2 _ (4307/2048) (isub (-511191093/1000000000) (-2518590897/5000000000) (imul_py (-5074570187/10000000000) (-5074522537/10000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-37340743/10000000000) (37340743/10000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (268584349/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8638761339/10000000000) := sin_encl2 _ (4307/2048) (iadd (268584349/312500000) (8638761339/10000000000) (imul_nn (8616689799/10000000000) (2154192677/2500000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-21990631/10000000000) (21990631/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-74970393/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-181899459/1000000000) := imul_px (-74970393/400000000) (-181899459/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (387957789/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (316736413/1000000000) := imul_nn (387957789/1250000000) (316736413/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (673154873/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13727721759/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25764410693/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26101955343/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1175713/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175713/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2301/1024) (2399/524288) (by norm_num) hx8
  have hc8 : (-629460077/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1555790521/2500000000) := cos_encl2 _ (2301/1024) (isub (-629460077/1000000000) (-1555790521/2500000000) (imul_py (-6258914189/10000000000) (-1251769733/2000000000) pt96.1 hd8.1 (by norm_num)) (imul_px (-35686581/10000000000) (35686581/10000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (777038133/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3913870587/5000000000) := sin_encl2 _ (2301/1024) (iadd (777038133/1000000000) (3913870587/5000000000) (imul_nn (1949755107/2500000000) (1949775519/2500000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-14319549/5000000000) (14319549/5000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-86173277/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1047779201/5000000000) := imul_px (-86173277/400000000) (-1047779201/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2616561751/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2679050401/10000000000) := imul_nn (2616561751/10000000000) (2679050401/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2261753107/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11632163357/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7095243111/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1798812859/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2484853/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2494859/1048576) := imul_nn (2484853/1048576) (2494859/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4863/2048) (5003/1048576) (by norm_num) hx9
  have hc9 : (-3616255413/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7166200673/10000000000) := cos_encl2 _ (4863/2048) (isub (-3616255413/5000000000) (-7166200673/10000000000) (imul_py (-7199396723/10000000000) (-899914347/1250000000) pt97.1 hd9.1 (by norm_num)) (imul_px (-33114103/10000000000) (33114103/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3452968741/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (278988659/400000000) := sin_encl2 _ (4863/2048) (iadd (3452968741/5000000000) (278988659/400000000) (imul_nn (6940287479/10000000000) (3470183239/5000000000) pt97.2 hd9.1 (by norm_num)) (imul_nx (-34349997/10000000000) (34349997/10000000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1164737397/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2268832551/10000000000) := imul_px (-1164737397/5000000000) (-2268832551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2186432737/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1123221701/5000000000) := imul_nn (2186432737/10000000000) (1123221701/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8979290741/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4681665403/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30567405181/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15513724573/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2603923/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2603923/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (637/256) (5229/1048576) (by norm_num) hx10
  have hc10 : (-1992766179/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-791034497/1000000000) := cos_encl2 _ (637/256) (isub (-1992766179/2500000000) (-791034497/1000000000) (imul_py (-7940754211/10000000000) (-317626219/400000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-6062101/2000000000) (6062101/2000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (301925907/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6117791037/10000000000) := sin_encl2 _ (637/256) (iadd (301925907/500000000) (6117791037/10000000000) (imul_nn (3798823/6250000) (6078192377/10000000000) pt98.2 hd10.1 (by norm_num)) (imul_nx (-1979933/500000000) (1979933/500000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-303949587/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2370051137/10000000000) := imul_px (-303949587/1250000000) (-2370051137/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1809225367/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1866250119/10000000000) := imul_nn (1809225367/10000000000) (1866250119/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1309538809/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6993279669/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8094157637/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6578739853/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1355885/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355885/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5307/2048) (2707/524288) (by norm_num) hx11
  have hc11 : (-1710151997/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1062080833/1250000000) := cos_encl2 _ (5307/2048) (isub (-1710151997/2000000000) (-1062080833/1250000000) (imul_py (-8523760133/10000000000) (-2130911629/2500000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-6749963/2500000000) (6749963/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2592607119/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (659162947/1250000000) := sin_encl2 _ (5307/2048) (iadd (2592607119/5000000000) (659162947/1250000000) (imul_nn (1045844811/2000000000) (5229293759/10000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-44009817/10000000000) (44009817/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-620835947/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-75682129/312500000) := imul_px (-620835947/2500000000) (-75682129/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1477959269/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (306298521/2000000000) := imul_nn (1477959269/10000000000) (306298521/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (4064350257/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4571451541/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33854589817/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3442519187/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (1405097/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410903/524288) := imul_nn (1405097/524288) (1410903/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1375/512) (2903/524288) (by norm_num) hx12
  have hc12 : (-9002394743/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2238371691/2500000000) := cos_encl2 _ (1375/512) (isub (-9002394743/10000000000) (-2238371691/2500000000) (imul_py (-280562799/312500000) (-8977871939/10000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-975407/400000000) (975407/400000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354235507/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4453726091/10000000000) := sin_encl2 _ (1375/512) (iadd (4354235507/10000000000) (4453726091/10000000000) (imul_nn (4403947043/10000000000) (880802911/2000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-3106971/625000000) (3106971/625000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-312475111/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2438417131/10000000000) := imul_px (-312475111/1250000000) (-2438417131/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (237168887/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (247343707/2000000000) := imul_nn (237168887/2000000000) (247343707/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1564549369/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (213303441/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8760108563/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7132382081/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp102 rp103 h1 h2
  have hx13 : (2900715/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912533/1048576) := imul_nn (2900715/1048576) (2912533/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5677/2048) (5909/1048576) (by norm_num) hx13
  have hc13 : (-9345004941/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-145377201/156250000) := cos_encl2 _ (5677/2048) (isub (-9345004941/10000000000) (-145377201/156250000) (imul_py (-2331161733/2500000000) (-9324498873/10000000000) pt101.1 hd13.1 (by norm_num)) (imul_px (-20358009/10000000000) (20358009/10000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1780003501/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (733031603/2000000000) := sin_encl2 _ (5677/2048) (iadd (1780003501/5000000000) (733031603/2000000000) (imul_nn (3612553827/10000000000) (361261119/1000000000) pt101.2 hd13.1 (by norm_num)) (imul_nx (-2101873/400000000) (2101873/400000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2490019343/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-607486111/2500000000) := imul_px (-2490019343/10000000000) (-607486111/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (929760131/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (976598131/10000000000) := imul_nn (929760131/10000000000) (976598131/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-462734987/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-148455017/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35970194383/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4579813567/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (35374047/2500000000) (448274519/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9698604169/2500000000) (1586905401/400000000) hT hI13 (by norm_num)
  have e3 := icmul (-32370251459/10000000000) (-7897319443/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1313132281/2000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (2132907943/2500000000) := iadd (1313132281/2000000000) (2132907943/2500000000) (iadd (1216747277/312500000) (5015113693/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1002110457/10000000000) (-32022211/1000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17746777573/10000000000) (-53568893/31250000) hM hI13 (by norm_num)
  have f3 := icmul (12086881703/10000000000) (12695775703/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (8610399/25000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (33372961/62500000) := isub (8610399/25000000) (33372961/62500000) (isub (16139935303/10000000000) (17426555463/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1313132281/2000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (8610399/25000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (33/64) (67/128) (693/640) (2235183/8388608) (1313132281/2000000000) (8610399/25000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2 : (12199/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12199/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1531/2048) (49/16384) (by norm_num) hx2
  have hc2 : (9141429/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3676920439/5000000000) := cos_encl2 _ (1531/2048) (isub (9141429/12500000) (3676920439/5000000000) (imul_nn (183336891/250000000) (3666754219/5000000000) pt104.1 hd2.1 (by norm_num)) (imul_px (-508311/250000000) (508311/250000000) pt104.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (677654091/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (852554537/1250000000) := sin_encl2 _ (1531/2048) (iadd (677654091/1000000000) (852554537/1250000000) (imul_nn (33992367/50000000) (3399251903/5000000000) pt104.2 hd2.1 (by norm_num)) (imul_px (-2193249/1000000000) (2193249/1000000000) pt104.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2530182239/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5116157757/10000000000) := imul_nn (2530182239/5000000000) (5116157757/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (293066247/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2372530807/5000000000) := imul_nn (293066247/625000000) (2372530807/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7530182239/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15116157757/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (293066247/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2372530807/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (311943/262144) := imul_nn (309369/262144) (311943/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2427/2048) (1287/262144) (by norm_num) hx3
  have hc3 : (1858447301/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807915341/10000000000) := cos_encl2 _ (2427/2048) (isub (1858447301/5000000000) (3807915341/10000000000) (imul_nn (3762382299/10000000000) (940606911/2500000000) pt105.1 hd3.1 (by norm_num)) (imul_px (-45487697/10000000000) (45487697/10000000000) pt105.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623313911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9283682879/10000000000) := sin_encl2 _ (2427/2048) (iadd (4623313911/5000000000) (9283682879/10000000000) (imul_nn (9265099519/10000000000) (4632605591/5000000000) pt105.2 hd3.1 (by norm_num)) (imul_px (-18471697/10000000000) (18471697/10000000000) pt105.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1036762969/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (428523117/2000000000) := imul_nn (1036762969/5000000000) (428523117/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (103167427/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (522368851/1000000000) := imul_nn (103167427/200000000) (522368851/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (1070868151/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8629386671/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4923715651/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2492187531/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4 : (1561473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1561473/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1531/1024) (6271/1048576) (by norm_num) hx4
  have hc4 : (348210971/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (407851469/5000000000) := cos_encl2 _ (1531/1024) (isub (348210971/5000000000) (407851469/5000000000) (imul_nn (756055679/10000000000) (756069201/10000000000) pt106.1 hd4.1 (by norm_num)) (imul_px (-59633737/10000000000) (59633737/10000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4983338509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975898671/10000000000) := sin_encl2 _ (1531/1024) (iadd (4983338509/5000000000) (9975898671/10000000000) (imul_nn (2492799671/2500000000) (1994275401/2000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-2260833/5000000000) (2260833/5000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (166723931/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (197406467/5000000000) := imul_nn (166723931/5000000000) (197406467/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (954411959/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2414245211/5000000000) := imul_nn (954411959/2000000000) (2414245211/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8733669139/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4413396569/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14619491097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7398620273/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913725/524288) := imul_nn (906435/524288) (913725/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3555/2048) (3645/524288) (by norm_num) hx5
  have hc5 : (-855765347/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314866947/2000000000) := cos_encl2 _ (3555/2048) (isub (-855765347/5000000000) (-314866947/2000000000) (imul_py (-205369071/1250000000) (-1642912861/10000000000) pt107.1 hd5.1 (by norm_num)) (imul_px (-34289063/5000000000) (34289063/5000000000) pt107.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4926225701/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9875534343/10000000000) := sin_encl2 _ (3555/2048) (iadd (4926225701/5000000000) (9875534343/10000000000) (imul_nn (4931936839/5000000000) (9864112067/10000000000) pt107.2 hd5.1 (by norm_num)) (imul_nx (-2855569/2500000000) (2855569/2500000000) pt107.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-29483411/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-167382133/2500000000) := imul_px (-29483411/400000000) (-167382133/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4190022097/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2126491499/5000000000) := imul_nn (4190022097/10000000000) (2126491499/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16730253003/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1061503609/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9404756597/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2381277943/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034755/1048576) := imul_nn (2018237/1048576) (2034755/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1979/1024) (8259/1048576) (by norm_num) hx6
  have hc6 : (-1806721079/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466003763/10000000000) := cos_encl2 _ (1979/1024) (isub (-1806721079/5000000000) (-3466003763/10000000000) (imul_py (-3539777861/10000000000) (-176983403/500000000) pt108.1 hd6.1 (by norm_num)) (imul_px (-73664297/10000000000) (73664297/10000000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (582772969/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2345104749/2500000000) := sin_encl2 _ (1979/1024) (iadd (582772969/625000000) (2345104749/2500000000) (imul_nn (9352248197/10000000000) (9352538303/10000000000) pt108.2 hd6.1 (by norm_num)) (imul_nx (-27880693/10000000000) (27880693/10000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-44203609/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-20905283/156250000) := imul_px (-44203609/312500000) (-20905283/156250000) hp6 hc6 (by norm_num)
  have hi6 : (719873809/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (29376417/80000000) := imul_nn (719873809/2000000000) (29376417/80000000) hp6 hs6 (by norm_num)
  have hS6 : (3063147503/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (977882477/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22408882239/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22722275669/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (2191743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209409/1048576) := imul_nn (2191743/1048576) (2209409/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2149/1024) (8833/1048576) (by norm_num) hx7
  have hc7 : (-319339237/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4963702787/10000000000) := cos_encl2 _ (2149/1024) (isub (-319339237/625000000) (-4963702787/10000000000) (imul_py (-5036654641/10000000000) (-2518237969/5000000000) pt109.1 hd7.1 (by norm_num)) (imul_px (-72773151/10000000000) (72773151/10000000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8596253477/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2170353897/2500000000) := sin_encl2 _ (2149/1024) (iadd (8596253477/10000000000) (2170353897/2500000000) (imul_nn (345547251/400000000) (863898779/1000000000) pt109.2 hd7.1 (by norm_num)) (imul_nx (-21213899/5000000000) (21213899/5000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1845085123/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-882708337/5000000000) := imul_px (-1845085123/10000000000) (-882708337/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3057388783/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (5015967/16000000) := imul_nn (3057388783/10000000000) (5015967/16000000) hp7 hs7 (by norm_num)
  have hS7 : (1683831549/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6940351479/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12733135511/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6464313761/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8 : (1171105/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1171105/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4593/2048) (4703/524288) (by norm_num) hx8
  have hc8 : (-1258957299/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154124003/10000000000) := cos_encl2 _ (4593/2048) (isub (-1258957299/2000000000) (-6154124003/10000000000) (imul_py (-3112290233/5000000000) (-389020627/625000000) pt110.1 hd8.1 (by norm_num)) (imul_px (-70206029/10000000000) (70206029/10000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7770380679/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (985295973/1250000000) := sin_encl2 _ (4593/2048) (iadd (7770380679/10000000000) (985295973/1250000000) (imul_nn (7826216789/10000000000) (3913265837/5000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-5583611/1000000000) (5583611/1000000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2119678747/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-407783359/2000000000) := imul_px (-2119678747/10000000000) (-407783359/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2574397211/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1327136947/5000000000) := imul_nn (2574397211/10000000000) (1327136947/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2270194729/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11841786163/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28040668233/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14255764469/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (1237359/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1237359/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4853/2048) (5009/524288) (by norm_num) hx9
  have hc9 : (-3616032609/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7098452813/10000000000) := cos_encl2 _ (4853/2048) (isub (-3616032609/5000000000) (-7098452813/10000000000) (imul_py (-3582711263/5000000000) (-1433019101/2000000000) pt111.1 hd9.1 (by norm_num)) (imul_px (-16660673/2500000000) (16660673/2500000000) pt111.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6906660759/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (440243419/625000000) := sin_encl2 _ (4853/2048) (iadd (6906660759/10000000000) (440243419/625000000) (imul_nn (1743779639/2500000000) (6975436907/10000000000) pt111.2 hd9.1 (by norm_num)) (imul_nx (-68457797/10000000000) (68457797/10000000000) pt111.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-457937509/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2209134297/10000000000) := imul_px (-457937509/2000000000) (-2209134297/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1074723011/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (69691011/312500000) := imul_nn (1074723011/5000000000) (69691011/312500000) hp9 hs9 (by norm_num)
  have hS9 : (90612861/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4816325933/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6038022851/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3074164129/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614433/1048576) := imul_nn (2593631/1048576) (2614433/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2543/1024) (10401/1048576) (by norm_num) hx10
  have hc10 : (-1992913869/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1962479333/2500000000) := cos_encl2 _ (2543/1024) (isub (-1992913869/2500000000) (-1962479333/2500000000) (imul_py (-1582196199/2000000000) (-7910591813/10000000000) pt112.1 hd10.1 (by norm_num)) (imul_px (-60674481/10000000000) (60674481/10000000000) pt112.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019060859/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097681659/5000000000) := sin_encl2 _ (2543/1024) (iadd (3019060859/5000000000) (3097681659/5000000000) (imul_nn (6116592057/10000000000) (6116892979/10000000000) pt112.2 hd10.1 (by norm_num)) (imul_nx (-78470339/10000000000) (78470339/10000000000) pt112.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-74638219/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2310015127/10000000000) := imul_px (-74638219/312500000) (-2310015127/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (888426713/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (928110123/5000000000) := imul_nn (888426713/5000000000) (928110123/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1668215773/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7322636739/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31966967681/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1018683173/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11 : (1350253/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1350253/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (331/128) (5523/524288) (by norm_num) hx11
  have hc11 : (-4275559327/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2109877637/2500000000) := cos_encl2 _ (331/128) (isub (-4275559327/5000000000) (-2109877637/2500000000) (imul_py (-2123887573/2500000000) (-849507891/1000000000) pt113.1 hd11.1 (by norm_num)) (imul_px (-27784181/5000000000) (27784181/5000000000) pt113.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (207408511/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1072898917/2000000000) := sin_encl2 _ (331/128) (iadd (207408511/400000000) (1072898917/2000000000) (imul_nn (659338417/1250000000) (659375003/1250000000) pt113.2 hd11.1 (by norm_num)) (imul_nx (-89494561/10000000000) (89494561/10000000000) pt113.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1218678507/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2360897653/10000000000) := imul_px (-1218678507/5000000000) (-2360897653/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (725264611/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (382265439/2500000000) := imul_nn (725264611/5000000000) (382265439/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2117753039/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2480869543/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33417496903/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8531730823/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410869/524288) := imul_nn (1399499/524288) (1410869/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5489/2048) (5685/524288) (by norm_num) hx12
  have hc12 : (-4501250973/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905423261/10000000000) := cos_encl2 _ (5489/2048) (isub (-4501250973/5000000000) (-8905423261/10000000000) (imul_py (-4477112903/5000000000) (-8953699401/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_px (-2413807/500000000) (2413807/500000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2177408821/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549265681/10000000000) := sin_encl2 _ (5489/2048) (iadd (2177408821/5000000000) (4549265681/10000000000) (imul_nn (4451910793/10000000000) (445217253/1000000000) pt114.2 hd12.1 (by norm_num)) (imul_nx (-97093151/10000000000) (97093151/10000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-306471093/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1189348897/5000000000) := imul_px (-306471093/1250000000) (-1189348897/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1163200761/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (309740211/2500000000) := imul_nn (1163200761/10000000000) (309740211/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (891868667/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (645760323/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (540323401/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4420735517/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13 : (2888687/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912273/1048576) := imul_nn (2888687/1048576) (2912273/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5665/2048) (11793/1048576) (by norm_num) hx13
  have hc13 : (-9344563007/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1852297459/2000000000) := cos_encl2 _ (5665/2048) (isub (-9344563007/10000000000) (-1852297459/2000000000) (imul_py (-9303319341/10000000000) (-9302730961/10000000000) pt115.1 hd13.1 (by norm_num)) (imul_px (-20621833/5000000000) (20621833/5000000000) pt115.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3562322071/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1885908467/5000000000) := sin_encl2 _ (5665/2048) (iadd (3562322071/10000000000) (1885908467/5000000000) (imul_nn (1833476769/5000000000) (3667185467/10000000000) pt115.2 hd13.1 (by norm_num)) (imul_nx (-104631467/10000000000) (104631467/10000000000) pt115.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2440504203/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2370817481/10000000000) := imul_px (-2440504203/10000000000) (-2370817481/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (911907037/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (492539623/5000000000) := imul_nn (911907037/10000000000) (492539623/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-656766869/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (212223811/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35492604701/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18175481691/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14 : (46445/16384) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (46819/16384) := imul_nn (46445/16384) (46819/16384) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5829/2048) (187/16384) (by norm_num) hx14
  have hc14 : (-9600081693/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4766501653/5000000000) := cos_encl2 _ (5829/2048) (isub (-9600081693/10000000000) (-4766501653/5000000000) (imul_py (-2391713517/2500000000) (-9566230931/10000000000) pt116.1 hd14.1 (by norm_num)) (imul_px (-265821/80000000) (265821/80000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (700463947/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (302042941/1000000000) := sin_encl2 _ (5829/2048) (iadd (700463947/2500000000) (302042941/1000000000) (imul_nn (2911047787/10000000000) (2911237411/10000000000) pt116.2 hd14.1 (by norm_num)) (imul_nx (-109191999/10000000000) (109191999/10000000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2411841699/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-469222621/2000000000) := imul_px (-2411841699/10000000000) (-469222621/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (689548757/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (379413313/5000000000) := imul_nn (689548757/10000000000) (379413313/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-383576071/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1066944647/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18091076729/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4638723751/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15 : (3050347/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3075221/1048576) := imul_nn (3050347/1048576) (3075221/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2991/1024) (12437/1048576) (by norm_num) hx15
  have hc15 : (-9783421389/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1946161317/2000000000) := cos_encl2 _ (2991/1024) (isub (-9783421389/10000000000) (-1946161317/2000000000) (imul_py (-9757457157/10000000000) (-9756770817/10000000000) pt119.1 hd15.1 (by norm_num)) (imul_px (-3245529/1250000000) (3245529/1250000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (41463697/200000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1152401127/5000000000) := sin_encl2 _ (2991/1024) (iadd (41463697/200000000) (1152401127/5000000000) (imul_nn (1094458281/5000000000) (1094535271/5000000000) pt119.2 hd15.1 (by norm_num)) (imul_nx (-452077/39062500) (452077/39062500) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-592680691/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1154303737/5000000000) := imul_px (-592680691/2500000000) (-1154303737/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (491857483/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (558500647/10000000000) := imul_nn (491857483/10000000000) (558500647/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1359832833/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-17353503/39062500) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36674010941/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7533658131/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16 : (3122947/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3148029/1048576) := imul_nn (3122947/1048576) (3148029/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1531/512) (12541/1048576) (by norm_num) hx16
  have hc16 : (-618981583/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4933465691/5000000000) := cos_encl2 _ (1531/512) (isub (-618981583/625000000) (-4933465691/5000000000) (imul_py (-9885671873/10000000000) (-9884964837/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-3606691/2000000000) (3606691/2000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1389469437/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1626043137/10000000000) := sin_encl2 _ (1531/512) (iadd (1389469437/10000000000) (1626043137/10000000000) (imul_nn (753851183/5000000000) (47119069/312500000) pt122.2 hd16.1 (by norm_num)) (imul_nx (-118232929/10000000000) (118232929/10000000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-72504751/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2262002389/10000000000) := imul_px (-72504751/312500000) (-2262002389/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (318537047/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (38093493/1000000000) := imul_nn (318537047/10000000000) (38093493/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1939870841/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6704499157/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (9248136997/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7609845117/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (3142733979/10000000000) (3697878791/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (19869044329/5000000000) (41200177079/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-72504751/19531250) (-2262002389/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (46067121/80000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4353008823/5000000000) := iadd (46067121/80000000) (4353008823/5000000000) (iadd (42880822637/10000000000) (4489805587/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8402065581/10000000000) (-7202098703/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-4533208517/2500000000) (-17340256869/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (318537047/625000000) (38093493/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (355404051/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5834142613/10000000000) := isub (355404051/1250000000) (5834142613/10000000000) (isub (1117273911/1250000000) (2186147073/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (46067121/80000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (355404051/1250000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (67/128) (17/32) (693/640) (3930417/16777216) (46067121/80000000) (355404051/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (341/320) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  rcases le_total t (275/256) with g1 | g1
  · 
    rcases le_total σ (67/128) with g2 | g2
    · 
      rcases le_total t (2739/2560) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (67/128) with g4 | g4
    · 
      rcases le_total t (2761/2560) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (341/320) ≤ |s.im| → |s.im| ≤ (693/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c37
end EM

#print axioms EM.RB_T110_c37.zeta_ne_zero_rect
