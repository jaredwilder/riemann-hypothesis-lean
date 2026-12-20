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

namespace RB_T110_c39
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

theorem pt0 : ((7263412909/10000000000) ≤ Real.cos (97/128) ∧ Real.cos (97/128) ≤ (726341291/1000000000)) ∧ ((6873342193/10000000000) ≤ Real.sin (97/128) ∧ Real.sin (97/128) ≤ (3436671097/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1806326363/5000000000) ≤ Real.cos (615/512) ∧ Real.cos (615/512) ≤ (3612652727/10000000000)) ∧ ((4662315419/5000000000) ≤ Real.sin (615/512) ∧ Real.sin (615/512) ≤ (9324630839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((54655797/1000000000) ≤ Real.cos (3105/2048) ∧ Real.cos (3105/2048) ≤ (546557971/10000000000)) ∧ ((9985052547/10000000000) ≤ Real.sin (3105/2048) ∧ Real.sin (3105/2048) ≤ (2496263137/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-939233207/5000000000) ≤ Real.cos (901/512) ∧ Real.cos (901/512) ≤ (-1878466413/10000000000)) ∧ ((4910991853/5000000000) ≤ Real.sin (901/512) ∧ Real.sin (901/512) ≤ (9821983707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-947409519/2500000000) ≤ Real.cos (4013/2048) ∧ Real.cos (4013/2048) ≤ (-151585523/400000000)) ∧ ((1156764367/1250000000) ≤ Real.sin (4013/2048) ∧ Real.sin (4013/2048) ≤ (9254114937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-132188811/250000000) ≤ Real.cos (2179/1024) ∧ Real.cos (2179/1024) ≤ (-5287552439/10000000000)) ∧ ((8487743469/10000000000) ≤ Real.sin (2179/1024) ∧ Real.sin (2179/1024) ≤ (848774347/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1616520169/2500000000) ≤ Real.cos (4657/2048) ∧ Real.cos (4657/2048) ≤ (-258643227/400000000)) ∧ ((3814111977/5000000000) ≤ Real.sin (4657/2048) ∧ Real.sin (4657/2048) ≤ (1525644791/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8680564199/10000000000) ≤ Real.cos (2685/1024) ∧ Real.cos (2685/1024) ≤ (-4340282099/5000000000)) ∧ ((1241163899/2500000000) ≤ Real.sin (2685/1024) ∧ Real.sin (2685/1024) ≤ (4964655597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4556620239/5000000000) ≤ Real.cos (5565/2048) ∧ Real.cos (5565/2048) ≤ (-9113240477/10000000000)) ∧ ((4116897861/10000000000) ≤ Real.sin (5565/2048) ∧ Real.sin (5565/2048) ≤ (2058448931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2359455601/2500000000) ≤ Real.cos (359/128) ∧ Real.cos (359/128) ≤ (-9437822403/10000000000)) ∧ ((826419547/2500000000) ≤ Real.sin (359/128) ∧ Real.sin (359/128) ≤ (3305678189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2418621049/2500000000) ≤ Real.cos (2955/1024) ∧ Real.cos (2955/1024) ≤ (-1934896839/2000000000)) ∧ ((2530682821/10000000000) ≤ Real.sin (2955/1024) ∧ Real.sin (2955/1024) ≤ (1265341411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9838138041/10000000000) ≤ Real.cos (6065/2048) ∧ Real.cos (6065/2048) ≤ (-245953451/250000000)) ∧ ((27999023/156250000) ≤ Real.sin (6065/2048) ∧ Real.sin (6065/2048) ≤ (1791937473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4969860371/5000000000) ≤ Real.cos (6209/2048) ∧ Real.cos (6209/2048) ≤ (-9939720741/10000000000)) ∧ ((1096335521/10000000000) ≤ Real.sin (6209/2048) ∧ Real.sin (6209/2048) ≤ (548167761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9990562789/10000000000) ≤ Real.cos (6345/2048) ∧ Real.cos (6345/2048) ≤ (-2497640697/2500000000)) ∧ ((217172269/5000000000) ≤ Real.sin (6345/2048) ∧ Real.sin (6345/2048) ≤ (434344539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((445884927/1250000000) ≤ Real.cos (1235/1024) ∧ Real.cos (1235/1024) ≤ (3567079417/10000000000)) ∧ ((2335539879/2500000000) ≤ Real.sin (1235/1024) ∧ Real.sin (1235/1024) ≤ (9342159517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((122010689/2500000000) ≤ Real.cos (3117/2048) ∧ Real.cos (3117/2048) ≤ (488042757/10000000000)) ∧ ((9988083613/10000000000) ≤ Real.sin (3117/2048) ∧ Real.sin (3117/2048) ≤ (4994041807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1950353743/10000000000) ≤ Real.cos (3619/2048) ∧ Real.cos (3619/2048) ≤ (-975176871/5000000000)) ∧ ((1961592417/2000000000) ≤ Real.sin (3619/2048) ∧ Real.sin (3619/2048) ≤ (4903981043/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-3861819463/10000000000) ≤ Real.cos (4029/2048) ∧ Real.cos (4029/2048) ≤ (-1930909731/5000000000)) ∧ ((4612113139/5000000000) ≤ Real.sin (4029/2048) ∧ Real.sin (4029/2048) ≤ (9224226279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-5357824369/10000000000) ≤ Real.cos (4375/2048) ∧ Real.cos (4375/2048) ≤ (-334864023/625000000)) ∧ ((8443560743/10000000000) ≤ Real.sin (4375/2048) ∧ Real.sin (4375/2048) ≤ (1055445093/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-6532875007/10000000000) ≤ Real.cos (4675/2048) ∧ Real.cos (4675/2048) ≤ (-3266437503/5000000000)) ∧ ((7571099269/10000000000) ≤ Real.sin (4675/2048) ∧ Real.sin (4675/2048) ≤ (757109927/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-7455188887/10000000000) ≤ Real.cos (1235/512) ∧ Real.cos (1235/512) ≤ (-3727594443/5000000000)) ∧ ((833105623/1250000000) ≤ Real.sin (1235/512) ∧ Real.sin (1235/512) ≤ (1332968997/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-2182753519/2500000000) ≤ Real.cos (5391/2048) ∧ Real.cos (5391/2048) ≤ (-349240563/400000000)) ∧ ((1218846617/2500000000) ≤ Real.sin (5391/2048) ∧ Real.sin (5391/2048) ≤ (4875386469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-1144617289/1250000000) ≤ Real.cos (5587/2048) ∧ Real.cos (5587/2048) ≤ (-9156938311/10000000000)) ∧ ((160750643/400000000) ≤ Real.sin (5587/2048) ∧ Real.sin (5587/2048) ≤ (1004691519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-473717539/500000000) ≤ Real.cos (5767/2048) ∧ Real.cos (5767/2048) ≤ (-9474350779/10000000000)) ∧ ((3199480787/10000000000) ≤ Real.sin (5767/2048) ∧ Real.sin (5767/2048) ≤ (799870197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-970347567/1000000000) ≤ Real.cos (2967/1024) ∧ Real.cos (2967/1024) ≤ (-9703475669/10000000000)) ∧ ((604284697/2500000000) ≤ Real.sin (2967/1024) ∧ Real.sin (2967/1024) ≤ (2417138789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-1232307663/1250000000) ≤ Real.cos (6089/2048) ∧ Real.cos (6089/2048) ≤ (-9858461303/10000000000)) ∧ ((1676526389/10000000000) ≤ Real.sin (6089/2048) ∧ Real.sin (6089/2048) ≤ (167652639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-4976181427/5000000000) ≤ Real.cos (3117/1024) ∧ Real.cos (3117/1024) ≤ (-9952362853/10000000000)) ∧ ((974922371/10000000000) ≤ Real.sin (3117/1024) ∧ Real.sin (3117/1024) ≤ (243730593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-9995120369/10000000000) ≤ Real.cos (3185/1024) ∧ Real.cos (3185/1024) ≤ (-624695023/625000000)) ∧ ((156180047/5000000000) ≤ Real.sin (3185/1024) ∧ Real.sin (3185/1024) ≤ (62472019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-9994961003/10000000000) ≤ Real.cos (6499/2048) ∧ Real.cos (6499/2048) ≤ (-4997480501/5000000000)) ∧ ((-19838661/625000000) ≤ Real.sin (6499/2048) ∧ Real.sin (6499/2048) ≤ (-12696743/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1022801907/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2572067477/5000000000) := imul_nn (1022801907/2000000000) (2572067477/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4838474267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1217193589/2500000000) := imul_nn (4838474267/10000000000) (1217193589/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3022801907/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7572067477/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4838474267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1217193589/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2062988003/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (65614527/312500000) := imul_nn (2062988003/10000000000) (65614527/312500000) hp3 hc3 (by norm_num)
  have hi3 : (2677571641/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (336810269/625000000) := imul_nn (2677571641/5000000000) (336810269/625000000) hp3 hs3 (by norm_num)
  have hS3 : (8588498769/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8621899909/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10193617549/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (512886933/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (32049039/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (288772143/10000000000) := imul_nn (32049039/1250000000) (288772143/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4964694773/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (31208597/62500000) := imul_nn (4964694773/10000000000) (31208597/62500000) hp4 hs4 (by norm_num)
  have hS4 : (348667797/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17532571961/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7579156161/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (762555709/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-214083427/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-818649059/10000000000) := imul_px (-214083427/2500000000) (-818649059/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4361874767/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4395635651/10000000000) := imul_nn (4361874767/10000000000) (4395635651/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8288528071/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8356961451/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19520187089/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19646749831/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1561983193/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1521544531/10000000000) := imul_px (-1561983193/10000000000) (-1521544531/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3745549427/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (946016749/2500000000) := imul_nn (3745549427/10000000000) (946016749/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (15015072949/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15192378371/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5816434129/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23430816827/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2012015203/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-984974953/5000000000) := imul_px (-2012015203/10000000000) (-984974953/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3175392277/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1608240681/5000000000) := imul_nn (3175392277/10000000000) (1608240681/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6501528873/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2644485693/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26441128793/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26647298189/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2298310029/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2255480701/10000000000) := imul_px (-2298310029/10000000000) (-2255480701/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2664876359/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (541466117/2000000000) := imul_nn (2664876359/10000000000) (541466117/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (10704747717/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2741736941/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (909562661/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14677314387/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-154690477/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-608161649/2500000000) := imul_px (-154690477/625000000) (-608161649/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2213716809/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (564080871/2500000000) := imul_nn (2213716809/10000000000) (564080871/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1645940017/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (533393823/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31319721961/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15805476129/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2576469399/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-633755913/2500000000) := imul_px (-2576469399/10000000000) (-633755913/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1817150921/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1859325213/10000000000) := imul_nn (1817150921/10000000000) (1859325213/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2826615343/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1499819379/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16568436441/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33470277471/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2625241127/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51699449/200000000) := imul_px (-2625241127/10000000000) (-51699449/200000000) hp11 hc11 (by norm_num)
  have hi11 : (1469149439/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (188850443/1250000000) := imul_nn (1469149439/10000000000) (188850443/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3027989559/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1707152533/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34606022321/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6996216203/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2637226701/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2598916843/10000000000) := imul_px (-2637226701/10000000000) (-2598916843/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (36337123/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (240548991/2000000000) := imul_nn (36337123/312500000) (240548991/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (195381429/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (815388223/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35768810257/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3618382597/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2934913/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2946943/1048576) := imul_nn (2934913/1048576) (2946943/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (359/128) (6015/1048576) (by norm_num) hx13
  have hc13 : (-1891356987/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-588669037/625000000) := cos_encl2 _ (359/128) (isub (-1891356987/2000000000) (-588669037/625000000) (imul_py (-2359455601/2500000000) (-9437667123/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-18962531/10000000000) (18962531/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3251485137/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (839954213/2500000000) := sin_encl2 _ (359/128) (iadd (3251485137/10000000000) (839954213/2500000000) (imul_nn (16528119/50000000) (3305678189/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-54138663/10000000000) (54138663/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2622841637/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-64655863/250000000) := imul_px (-2622841637/10000000000) (-64655863/250000000) hp13 hc13 (by norm_num)
  have hi13 : (11160111/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (465923017/5000000000) := imul_nn (11160111/125000000) (465923017/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2232078779/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1770846297/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36661619137/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9278918001/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3019753/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3032087/1048576) := imul_nn (3019753/1048576) (3032087/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2955/1024) (6167/1048576) (by norm_num) hx14
  have hc14 : (-387574717/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4829716573/5000000000) := cos_encl2 _ (2955/1024) (isub (-387574717/400000000) (-4829716573/5000000000) (imul_py (-2418621049/2500000000) (-15478907/16000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-14883729/10000000000) (14883729/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2473740417/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1293790729/5000000000) := sin_encl2 _ (2955/1024) (iadd (2473740417/10000000000) (1293790729/5000000000) (imul_nn (2530639053/10000000000) (1265341411/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-14224659/2500000000) (14224659/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2589593901/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-511022861/2000000000) := imul_px (-2589593901/10000000000) (-511022861/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (654354083/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (691560607/10000000000) := imul_nn (654354083/10000000000) (691560607/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-120541817/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2162980301/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1865798661/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37807232611/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3099153/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3111407/1048576) := imul_nn (3099153/1048576) (3111407/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6065/2048) (6127/1048576) (by norm_num) hx15
  have hc15 : (-9848608623/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2456874877/2500000000) := cos_encl2 _ (6065/2048) (isub (-9848608623/10000000000) (-2456874877/2500000000) (imul_py (-9838138041/10000000000) (-983797009/1000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5235291/5000000000) (5235291/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1734421041/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1849423313/10000000000) := sin_encl2 _ (6065/2048) (iadd (1734421041/10000000000) (1849423313/10000000000) (imul_nn (1791906881/10000000000) (1791937473/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-718573/125000000) (718573/125000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1271450627/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2451902/9765625) := imul_px (-1271450627/5000000000) (-2451902/9765625) hp15 hc15 (by norm_num)
  have hi15 : (443113077/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (477519317/10000000000) := imul_nn (443113077/10000000000) (477519317/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3682286967/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-27346833/40000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37759086297/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4785593991/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3172511/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3185505/1048576) := imul_nn (3172511/1048576) (3185505/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6209/2048) (6497/1048576) (by norm_num) hx16
  have hc16 : (-4973256831/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-19399877/19531250) := cos_encl2 _ (6209/2048) (isub (-4973256831/5000000000) (-19399877/19531250) (imul_py (-4969860371/5000000000) (-1242441243/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-169823/250000000) (169823/250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1034727747/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1157922251/10000000000) := sin_encl2 _ (6209/2048) (iadd (1034727747/10000000000) (1157922251/10000000000) (imul_nn (274078619/2500000000) (548167761/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-61586729/10000000000) (61586729/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1243314801/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-614108559/2500000000) := imul_px (-1243314801/5000000000) (-614108559/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (127947647/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (289480701/10000000000) := imul_nn (127947647/5000000000) (289480701/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-615700221/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4646571243/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38014981591/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38574232629/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3242121/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3255159/1048576) := imul_nn (3242121/1048576) (3255159/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6345/2048) (6519/1048576) (by norm_num) hx17
  have hc17 : (-9993263111/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-624229337/625000000) := cos_encl2 _ (6345/2048) (isub (-9993263111/10000000000) (-624229337/625000000) (imul_py (-9990562789/10000000000) (-4995184857/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-1350161/5000000000) (1350161/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (186112393/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (496455897/10000000000) := sin_encl2 _ (6345/2048) (iadd (186112393/5000000000) (496455897/10000000000) (imul_nn (27146009/625000000) (434344539/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-31055679/5000000000) (31055679/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2423723763/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-598925771/2500000000) := imul_px (-2423723763/10000000000) (-598925771/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (89284099/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (60204157/5000000000) := imul_nn (89284099/10000000000) (60204157/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-12274927299/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1168884557/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3810426569/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (38694640943/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (5798763231/10000000000) (122749273/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1663489349/400000000) (21198919501/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-41203303971/10000000000) (-10181738107/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1236538597/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (488021889/625000000) := iadd (1236538597/2000000000) (488021889/625000000) (iadd (11846499239/2500000000) (12133825663/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13449676201/10000000000) (-1275727911/1000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-2418415059/1250000000) (-18903288057/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (1517829683/10000000000) (1023470669/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1703335259/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5072211679/10000000000) := isub (1703335259/5000000000) (5072211679/10000000000) (isub (340850741/625000000) (3295020681/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1236538597/2000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1703335259/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (129/256) (561/512) (4069075/16777216) (1236538597/2000000000) (1703335259/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (10200363/20000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2565112677/5000000000) := imul_nn (10200363/20000000) (2565112677/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4825391267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1213902331/2500000000) := imul_nn (4825391267/10000000000) (1213902331/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (30200363/20000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7565112677/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4825391267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1213902331/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (256769239/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1045336711/5000000000) := imul_nn (256769239/1250000000) (1045336711/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5332211581/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2682943511/5000000000) := imul_nn (5332211581/10000000000) (2682943511/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4288583853/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2152612347/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (317425089/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5110748173/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (127503833/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (287212619/10000000000) := imul_nn (127503833/5000000000) (287212619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (246894147/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (496640861/1000000000) := imul_nn (246894147/500000000) (496640861/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (8704671539/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3501622279/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3773871447/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3796976239/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-106370859/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-40675927/500000000) := imul_px (-106370859/1250000000) (-40675927/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4334538657/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2184043607/5000000000) := imul_nn (4334538657/10000000000) (2184043607/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8279188103/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3338918571/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3886004889/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1955599217/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1551088969/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-755466151/5000000000) := imul_px (-1551088969/10000000000) (-755466151/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (92985639/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (751534921/2000000000) := imul_nn (92985639/250000000) (751534921/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (15007287237/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15183660553/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4629890001/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (932546671/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1996779437/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-391006557/2000000000) := imul_px (-1996779437/10000000000) (-391006557/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3151347143/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3192124907/10000000000) := imul_nn (3151347143/10000000000) (3192124907/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (65052539/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1653578471/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6575199287/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13252895841/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2279717089/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2237233767/10000000000) := imul_px (-2279717089/10000000000) (-2237233767/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1321658699/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2685428737/10000000000) := imul_nn (1321658699/5000000000) (2685428737/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10730790711/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10991394001/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14472057273/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29191220419/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-613473827/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-120592843/500000000) := imul_px (-613473827/2500000000) (-120592843/500000000) hp9 hc9 (by norm_num)
  have hi9 : (2194798077/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2237040427/10000000000) := imul_nn (2194798077/10000000000) (2237040427/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8276895403/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8579537141/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31138912623/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15714130423/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2553399579/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-125616213/500000000) := imul_px (-2553399579/10000000000) (-125616213/500000000) hp10 hc10 (by norm_num)
  have hi10 : (360175917/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1842676733/10000000000) := imul_nn (360175917/2000000000) (1842676733/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (357718489/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6067212881/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2058737013/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33270937579/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2600766321/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2560872179/10000000000) := imul_px (-2600766321/10000000000) (-2560872179/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (727726117/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (299343701/2000000000) := imul_nn (727726117/5000000000) (299343701/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3122729503/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1753170351/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17197622221/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8691914021/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2611751637/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2573811859/10000000000) := imul_px (-2611751637/10000000000) (-2573811859/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (287888913/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (37222709/312500000) := imul_nn (287888913/2500000000) (37222709/312500000) hp12 hs12 (by norm_num)
  have hS12 : (255488933/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (932528843/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17773400047/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8989695693/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13 : (2934913/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2946943/1048576) := imul_nn (2934913/1048576) (2946943/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (359/128) (6015/1048576) (by norm_num) hx13
  have hc13 : (-1891356987/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-588669037/625000000) := cos_encl2 _ (359/128) (isub (-1891356987/2000000000) (-588669037/625000000) (imul_py (-2359455601/2500000000) (-9437667123/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-18962531/10000000000) (18962531/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3251485137/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (839954213/2500000000) := sin_encl2 _ (359/128) (iadd (3251485137/10000000000) (839954213/2500000000) (imul_nn (16528119/50000000) (3305678189/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-54138663/10000000000) (54138663/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-649173407/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-256045173/1000000000) := imul_px (-649173407/2500000000) (-256045173/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (176781651/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (922556141/10000000000) := imul_nn (176781651/2000000000) (922556141/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1042857881/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1627922887/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36430708349/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36881338913/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14 : (3019753/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3032087/1048576) := imul_nn (3019753/1048576) (3032087/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2955/1024) (6167/1048576) (by norm_num) hx14
  have hc14 : (-387574717/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4829716573/5000000000) := cos_encl2 _ (2955/1024) (isub (-387574717/400000000) (-4829716573/5000000000) (imul_py (-2418621049/2500000000) (-15478907/16000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-14883729/10000000000) (14883729/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2473740417/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1293790729/5000000000) := sin_encl2 _ (2955/1024) (iadd (2473740417/10000000000) (1293790729/5000000000) (imul_nn (2530639053/10000000000) (1265341411/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-14224659/2500000000) (14224659/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-512607109/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2528909177/10000000000) := imul_px (-512607109/2000000000) (-2528909177/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (32382153/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (6844681/100000000) := imul_nn (32382153/500000000) (6844681/100000000) hp14 hs14 (by norm_num)
  have hS14 : (-4648751307/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-64950501/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37078351409/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37565807013/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15 : (3099153/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3111407/1048576) := imul_nn (3099153/1048576) (3111407/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6065/2048) (6127/1048576) (by norm_num) hx15
  have hc15 : (-9848608623/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2456874877/2500000000) := cos_encl2 _ (6065/2048) (isub (-9848608623/10000000000) (-2456874877/2500000000) (imul_py (-9838138041/10000000000) (-983797009/1000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5235291/5000000000) (5235291/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1734421041/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1849423313/10000000000) := sin_encl2 _ (6065/2048) (iadd (1734421041/10000000000) (1849423313/10000000000) (imul_nn (1791906881/10000000000) (1791937473/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-718573/125000000) (718573/125000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-125807179/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2484327907/10000000000) := imul_px (-125807179/500000000) (-2484327907/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (438450349/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (472494621/10000000000) := imul_nn (438450349/10000000000) (472494621/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7164894887/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6641159971/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18758400879/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19019150817/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3268695923/10000000000) (3554459573/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (20473035959/5000000000) (41678685971/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-377421537/100000000) (-7452983721/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6472614141/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7968226939/10000000000) := iadd (6472614141/10000000000) (7968226939/10000000000) (iadd (44214767841/10000000000) (5654143193/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3925298859/5000000000) (-7248203499/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-9435281851/5000000000) (-3693060173/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (1315351047/2000000000) (1417483863/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (440910479/1250000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (630700621/1250000000) := isub (440910479/1250000000) (630700621/1250000000) (isub (10614703147/10000000000) (11622360203/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6472614141/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (440910479/1250000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (129/256) (65/128) (561/512) (4286279/16777216) (6472614141/10000000000) (440910479/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5099525319/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5130136339/10000000000) := imul_nn (5099525319/10000000000) (5130136339/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (194129383/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (305251603/625000000) := imul_nn (194129383/400000000) (305251603/625000000) hp2 hs2 (by norm_num)
  have hS2 : (15099525319/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15130136339/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (194129383/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (305251603/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt77.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2037634533/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2072504767/10000000000) := imul_nn (2037634533/10000000000) (2072504767/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5365622367/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5398682679/10000000000) := imul_nn (5365622367/10000000000) (5398682679/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4284289963/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8601320553/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5109428471/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10282708327/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (56942857/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (129516719/5000000000) := imul_nn (56942857/2500000000) (129516719/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2483158751/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2497388261/5000000000) := imul_nn (2483158751/5000000000) (2497388261/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (217061641/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1091354659/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3796293611/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15277484849/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-444060337/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-17019127/200000000) := imul_px (-444060337/5000000000) (-17019127/200000000) hp5 hc5 (by norm_num)
  have hi5 : (871118679/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2194708301/5000000000) := imul_nn (871118679/2000000000) (2194708301/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8238405303/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8305359097/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19540767839/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19666901451/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1591830473/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-775214643/5000000000) := imul_px (-1591830473/10000000000) (-775214643/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3733138097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3772159901/10000000000) := imul_nn (3733138097/10000000000) (3772159901/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14884980133/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3765072227/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1454619121/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2929882669/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1019349989/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1996184779/10000000000) := imul_px (-1019349989/5000000000) (-1996184779/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3158584917/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1600008643/5000000000) := imul_nn (3158584917/10000000000) (1600008643/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2569256031/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13064104129/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26432490853/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13319539319/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-290278073/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2278606469/10000000000) := imul_px (-290278073/1250000000) (-2278606469/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (165275079/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2687577831/10000000000) := imul_nn (165275079/625000000) (2687577831/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10524055571/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (539274883/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29076892117/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29326656469/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-155988269/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-306642359/1250000000) := imul_px (-155988269/625000000) (-306642359/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1095340947/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (223363877/1000000000) := imul_nn (1095340947/5000000000) (223363877/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (8028243267/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2083089697/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31267574011/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31560295239/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-518850837/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1276447701/5000000000) := imul_px (-518850837/2000000000) (-1276447701/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (179212701/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (917129659/5000000000) := imul_nn (179212701/1000000000) (917129659/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2716994541/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2889731693/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33059701021/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33394554557/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-528076173/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1300055881/5000000000) := imul_px (-528076173/2000000000) (-1300055881/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1442277837/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (742048359/5000000000) := imul_nn (1442277837/10000000000) (742048359/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2793608217/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (397418953/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17250989429/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1395146051/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2649611989/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1305818589/5000000000) := imul_px (-2649611989/10000000000) (-1305818589/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1134836073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (293578467/2500000000) := imul_nn (1134836073/10000000000) (293578467/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (35999057/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (283857223/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35636814931/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36052965143/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2946909/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958499/1048576) := imul_nn (2946909/1048576) (2958499/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5767/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-593252053/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1182065503/1250000000) := cos_encl2 _ (5767/2048) (isub (-593252053/625000000) (-1182065503/1250000000) (imul_py (-473717539/500000000) (-2368551523/2500000000) pt87.1 hd13.1 (by norm_num)) (imul_px (-4420517/2500000000) (4420517/2500000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1573535761/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (406480149/1250000000) := sin_encl2 _ (5767/2048) (iadd (1573535761/5000000000) (406480149/1250000000) (imul_nn (1599715963/5000000000) (799870197/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-13090101/2500000000) (13090101/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-526523531/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2596619167/10000000000) := imul_px (-526523531/2000000000) (-2596619167/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (864138473/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (450949479/5000000000) := imul_nn (864138473/10000000000) (450949479/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2488621427/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2028904721/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9125238351/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36954864101/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1516043/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1522165/524288) := imul_nn (1516043/524288) (1522165/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2967/1024) (3061/524288) (by norm_num) hx14
  have hc14 : (-242939697/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4844599039/5000000000) := cos_encl2 _ (2967/1024) (isub (-242939697/250000000) (-4844599039/5000000000) (imul_py (-970347567/1000000000) (-606456893/625000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-1411221/1000000000) (1411221/1000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (18883559/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (494758301/2000000000) := sin_encl2 _ (2967/1024) (iadd (18883559/80000000) (494758301/2000000000) (imul_nn (2417097591/10000000000) (2417138789/10000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-14163179/2500000000) (14163179/2500000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-519427201/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-160186733/625000000) := imul_px (-519427201/2000000000) (-160186733/625000000) hp14 hc14 (by norm_num)
  have hi14 : (312192567/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (661148947/10000000000) := imul_nn (312192567/5000000000) (661148947/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-635719679/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4591892449/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18562669269/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4702001631/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1555677/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1561891/524288) := imul_nn (1555677/524288) (1561891/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6089/2048) (3107/524288) (by norm_num) hx15
  have hc15 : (-4934198311/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-78786823/80000000) := cos_encl2 _ (6089/2048) (isub (-4934198311/5000000000) (-78786823/80000000) (imul_py (-1232307663/1250000000) (-9858288193/10000000000) pt89.1 hd15.1 (by norm_num)) (imul_px (-4967659/5000000000) (4967659/5000000000) pt89.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (404518601/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (346989787/2000000000) := sin_encl2 _ (6089/2048) (iadd (404518601/2500000000) (346989787/2000000000) (imul_nn (1676496949/10000000000) (167652639/1000000000) pt89.2 hd15.1 (by norm_num)) (imul_nx (-11684509/2000000000) (11684509/2000000000) pt89.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-4976583/19531250) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-503215061/2000000000) := imul_px (-4976583/19531250) (-503215061/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (25836789/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (447962143/10000000000) := imul_nn (25836789/625000000) (447962143/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-954220991/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3553983877/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (18769363581/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38063975191/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (99547/32768) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (99941/32768) := imul_nn (99547/32768) (99941/32768) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3117/1024) (197/32768) (by norm_num) hx16
  have hc16 : (-2489556013/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9946321797/10000000000) := cos_encl2 _ (3117/1024) (isub (-2489556013/2500000000) (-9946321797/10000000000) (imul_py (-4976181427/5000000000) (-1990436599/2000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-2930599/5000000000) (2930599/5000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (183014303/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1034755609/10000000000) := sin_encl2 _ (3117/1024) (iadd (183014303/2000000000) (1034755609/10000000000) (imul_nn (60931547/625000000) (243730593/2500000000) pt90.2 hd16.1 (by norm_num)) (imul_nx (-59833237/10000000000) (59833237/10000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2489557201/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-614948461/2500000000) := imul_px (-2489557201/10000000000) (-614948461/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (56575871/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (129344513/5000000000) := imul_nn (56575871/2500000000) (129344513/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-10123325129/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4783880799/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18882515323/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38322664217/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (813739/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (816981/262144) := imul_nn (813739/262144) (816981/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3185/1024) (1621/262144) (by norm_num) hx17
  have hc17 : (-9997051887/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9992997757/10000000000) := cos_encl2 _ (3185/1024) (isub (-9997051887/10000000000) (-9992997757/10000000000) (imul_py (-9995120369/10000000000) (-399797171/400000000) pt91.1 hd17.1 (by norm_num)) (imul_px (-965759/5000000000) (965759/5000000000) pt91.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (250548053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (93541541/2500000000) := sin_encl2 _ (3185/1024) (iadd (250548053/10000000000) (93541541/2500000000) (imul_nn (156177061/5000000000) (62472019/2000000000) pt91.2 hd17.1 (by norm_num)) (imul_nx (-61806069/10000000000) (61806069/10000000000) pt91.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2424642677/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1198490589/5000000000) := imul_px (-2424642677/10000000000) (-1198490589/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (30048989/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (90748679/10000000000) := imul_nn (30048989/5000000000) (90748679/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-6273983903/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1495592847/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2364070539/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1200419153/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp93 rp94 h1 h2
  have hx18 : (3320829/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3334147/1048576) := imul_nn (3320829/1048576) (3334147/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6499/2048) (6659/1048576) (by norm_num) hx18
  have hc18 : (-1249622097/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1998548737/2000000000) := cos_encl2 _ (6499/2048) (isub (-1249622097/1250000000) (-1998548737/2000000000) (imul_py (-9994961003/10000000000) (-4997379729/5000000000) pt92.1 hd18.1 (by norm_num)) (imul_nx (-2015773/10000000000) (2015773/10000000000) pt92.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-380891749/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-253939001/10000000000) := sin_encl2 _ (6499/2048) (iadd (-380891749/10000000000) (-253939001/10000000000) (imul_py (-19838661/625000000) (-158706087/5000000000) pt92.2 hd18.1 (by norm_num)) (imul_nx (-63473173/10000000000) (63473173/10000000000) pt92.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1178155687/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2328867769/10000000000) := imul_px (-1178155687/5000000000) (-2328867769/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-44888549/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-59181979/10000000000) := imul_px (-44888549/5000000000) (-59181979/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-745213959/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2858722109/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (18867675763/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (38354230917/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (886371357/1250000000) (745213959/1000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (4134674259/1000000000) (42189654009/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-10603401183/2500000000) (-20959809921/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (3012054357/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7722173757/10000000000) := iadd (3012054357/5000000000) (7722173757/10000000000) (iadd (24218856723/5000000000) (49641793599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8197353549/5000000000) (-15661553741/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-19177115459/10000000000) (-9360136023/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (-403996941/2500000000) (-532637811/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (339084057/1000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2565774741/5000000000) := isub (339084057/1000000000) (2565774741/5000000000) (isub (581391237/2500000000) (1757780859/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3012054357/5000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (339084057/1000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (1/2) (129/256) (11/10) (1977215/8388608) (3012054357/5000000000) (339084057/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5085736449/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5116264591/10000000000) := imul_nn (5085736449/10000000000) (5116264591/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (302506979/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (304426211/625000000) := imul_nn (302506979/625000000) (304426211/625000000) hp2 hs2 (by norm_num)
  have hS2 : (15085736449/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15116264591/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (302506979/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (304426211/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt77.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (202890901/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1031814817/5000000000) := imul_nn (202890901/1000000000) (1031814817/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5342645793/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (268778189/500000000) := imul_nn (5342645793/10000000000) (268778189/500000000) hp3 hs3 (by norm_num)
  have hS3 : (17114645459/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (687195769/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10182757457/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2561595789/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (56635337/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (257634519/10000000000) := imul_nn (56635337/2500000000) (257634519/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2469748453/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2483901023/5000000000) := imul_nn (2469748453/5000000000) (2483901023/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17341186807/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2179691093/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15122254363/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7607092601/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-882554623/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-845623359/10000000000) := imul_px (-882554623/10000000000) (-845623359/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4328296651/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4361907141/10000000000) := imul_nn (4328296651/10000000000) (4361907141/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2057329023/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3318381077/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9725275507/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19576092343/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-395182019/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1539615597/10000000000) := imul_px (-395182019/2500000000) (-1539615597/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (741420159/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3745850557/10000000000) := imul_nn (741420159/2000000000) (3745850557/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3719476027/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3763072447/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23157651809/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (233219429/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-404652429/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1981068999/10000000000) := imul_px (-404652429/2000000000) (-1981068999/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1567333527/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (99243297/312500000) := imul_nn (1567333527/5000000000) (99243297/312500000) hp7 hs7 (by norm_num)
  have hS7 : (12854641963/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13071220789/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26292318863/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6624432101/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1151719089/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2260172447/10000000000) := imul_px (-1151719089/5000000000) (-2260172447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2623007947/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2665835779/10000000000) := imul_nn (2623007947/10000000000) (2665835779/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2110240757/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5405524171/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2891532681/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29163564183/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-61862063/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1216087003/5000000000) := imul_px (-61862063/250000000) (-1216087003/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1085980011/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2214549581/10000000000) := imul_nn (1085980011/5000000000) (2214549581/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1615344253/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (261839823/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1942955427/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7844528441/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2571025119/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1265017991/5000000000) := imul_px (-2571025119/10000000000) (-1265017991/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (888039873/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1817835279/10000000000) := imul_nn (888039873/5000000000) (1817835279/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2752848073/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2924419177/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16431683289/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33195949043/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-163485307/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-321983793/1250000000) := imul_px (-163485307/625000000) (-321983793/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (714415581/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1470260663/10000000000) := imul_nn (714415581/5000000000) (1470260663/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1444965617/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (327296801/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1714609887/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17333104853/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1312008643/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2586409319/10000000000) := imul_px (-1312008643/5000000000) (-2586409319/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (561936899/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1162970239/10000000000) := imul_nn (561936899/5000000000) (1162970239/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (66478487/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (686558691/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17708035769/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7165835989/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13 : (2946909/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958499/1048576) := imul_nn (2946909/1048576) (2958499/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5767/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-593252053/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1182065503/1250000000) := cos_encl2 _ (5767/2048) (isub (-593252053/625000000) (-1182065503/1250000000) (imul_py (-473717539/500000000) (-2368551523/2500000000) pt87.1 hd13.1 (by norm_num)) (imul_px (-4420517/2500000000) (4420517/2500000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1573535761/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (406480149/1250000000) := sin_encl2 _ (5767/2048) (iadd (1573535761/5000000000) (406480149/1250000000) (imul_nn (1599715963/5000000000) (799870197/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-13090101/2500000000) (13090101/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-521274437/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-51414657/200000000) := imul_px (-521274437/2000000000) (-51414657/200000000) hp13 hc13 (by norm_num)
  have hi13 : (85552367/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (446453809/5000000000) := imul_nn (85552367/1000000000) (446453809/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2340458237/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1884174159/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4533949401/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36722087563/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14 : (1516043/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1522165/524288) := imul_nn (1516043/524288) (1522165/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2967/1024) (3061/524288) (by norm_num) hx14
  have hc14 : (-242939697/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4844599039/5000000000) := cos_encl2 _ (2967/1024) (isub (-242939697/250000000) (-4844599039/5000000000) (imul_py (-970347567/1000000000) (-606456893/625000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-1411221/1000000000) (1411221/1000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (18883559/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (494758301/2000000000) := sin_encl2 _ (2967/1024) (iadd (18883559/80000000) (494758301/2000000000) (imul_nn (2417097591/10000000000) (2417138789/10000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-14163179/2500000000) (14163179/2500000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2570500299/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-50734037/200000000) := imul_px (-2570500299/10000000000) (-50734037/200000000) hp14 hc14 (by norm_num)
  have hi14 : (617981471/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (40898021/625000000) := imul_nn (617981471/10000000000) (40898021/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-613869817/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4420876009/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36889576679/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37376455899/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15 : (1555677/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1561891/524288) := imul_nn (1555677/524288) (1561891/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6089/2048) (3107/524288) (by norm_num) hx15
  have hc15 : (-4934198311/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-78786823/80000000) := cos_encl2 _ (6089/2048) (isub (-4934198311/5000000000) (-78786823/80000000) (imul_py (-1232307663/1250000000) (-9858288193/10000000000) pt89.1 hd15.1 (by norm_num)) (imul_px (-4967659/5000000000) (4967659/5000000000) pt89.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (404518601/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (346989787/2000000000) := sin_encl2 _ (6089/2048) (iadd (404518601/2500000000) (346989787/2000000000) (imul_nn (1676496949/10000000000) (167652639/1000000000) pt89.2 hd15.1 (by norm_num)) (imul_nx (-11684509/2000000000) (11684509/2000000000) pt89.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-126059953/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1244799751/5000000000) := imul_px (-126059953/500000000) (-1244799751/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (409038677/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (221624231/5000000000) := imul_nn (409038677/10000000000) (221624231/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1858039399/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6910475511/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9324653839/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37819704361/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16 : (99547/32768) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (99941/32768) := imul_nn (99547/32768) (99941/32768) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3117/1024) (197/32768) (by norm_num) hx16
  have hc16 : (-2489556013/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9946321797/10000000000) := cos_encl2 _ (3117/1024) (isub (-2489556013/2500000000) (-9946321797/10000000000) (imul_py (-4976181427/5000000000) (-1990436599/2000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-2930599/5000000000) (2930599/5000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (183014303/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1034755609/10000000000) := sin_encl2 _ (3117/1024) (iadd (183014303/2000000000) (1034755609/10000000000) (imul_nn (60931547/625000000) (243730593/2500000000) pt90.2 hd16.1 (by norm_num)) (imul_nx (-59833237/10000000000) (59833237/10000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1231370161/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-608324137/2500000000) := imul_px (-1231370161/5000000000) (-608324137/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (111932853/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (127951247/5000000000) := imul_nn (111932853/5000000000) (127951247/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4947448959/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9343772059/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18761240531/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7615121371/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (459888781/1000000000) (981759403/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (41113499757/10000000000) (41883167541/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1231370161/312500000) (-608324137/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1261708483/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1964804947/2500000000) := iadd (1261708483/2000000000) (1964804947/2500000000) (iadd (45712387567/10000000000) (11697991139/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1088438771/1000000000) (-2559500061/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-18889070589/10000000000) (-18468096147/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (111932853/312500000) (127951247/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3489268533/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5069219049/10000000000) := isub (3489268533/10000000000) (5069219049/10000000000) (isub (7583708437/10000000000) (1730214069/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1261708483/2000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3489268533/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (129/256) (65/128) (11/10) (2074563/8388608) (1261708483/2000000000) (3489268533/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (158949721/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5116353479/10000000000) := imul_nn (158949721/312500000) (5116353479/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4812343847/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4842479997/10000000000) := imul_nn (4812343847/10000000000) (4842479997/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (471449721/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15116353479/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4812343847/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4842479997/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1022678733/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2081720781/10000000000) := imul_nn (1022678733/5000000000) (2081720781/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5309377601/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2671454663/5000000000) := imul_nn (5309377601/10000000000) (2671454663/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8565874269/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (859903713/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1265215181/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10185389323/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (31703807/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (35707691/1250000000) := imul_nn (31703807/1250000000) (35707691/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (491121511/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2469793769/5000000000) := imul_nn (491121511/1000000000) (2469793769/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8692689497/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4370933947/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7516468279/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15124976861/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-42281691/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-404210041/5000000000) := imul_px (-42281691/500000000) (-404210041/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4307373373/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4340712189/10000000000) := imul_nn (4307373373/10000000000) (4340712189/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8269872587/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8337657853/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19340309931/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (389313781/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1540270687/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1500394121/10000000000) := imul_px (-1540270687/10000000000) (-1500394121/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1846741987/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3731466189/10000000000) := imul_nn (1846741987/5000000000) (3731466189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14999474487/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3034984317/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4606758781/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23197155239/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-990829583/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-388045671/2000000000) := imul_px (-990829583/5000000000) (-388045671/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (390935457/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3167953087/10000000000) := imul_nn (390935457/1250000000) (3167953087/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13017815321/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1323469323/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26161277561/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13182554163/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2261274097/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-443826961/2000000000) := imul_px (-2261274097/10000000000) (-443826961/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2621933267/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (665925881/2500000000) := imul_nn (2621933267/10000000000) (665925881/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1344567653/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (440622337/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7195802707/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (580576237/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-608230999/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1195622407/5000000000) := imul_px (-608230999/2500000000) (-1195622407/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (544010261/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (443584477/2000000000) := imul_nn (544010261/2500000000) (443584477/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (2080904307/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8624313611/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (967476621/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6249346847/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-506107133/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-622457203/2500000000) := imul_px (-506107133/2000000000) (-622457203/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (44618861/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (114136053/625000000) := imul_nn (44618861/250000000) (114136053/625000000) hp10 hs10 (by norm_num)
  have hS10 : (5793081563/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6134484799/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4093000789/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33072911083/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-103060753/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-634249331/2500000000) := imul_px (-103060753/400000000) (-634249331/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1441883141/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1482764281/10000000000) := imul_nn (1441883141/10000000000) (1482764281/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1608281369/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (143899499/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34185889453/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8638918841/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1293261349/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-20391597/80000000) := imul_px (-1293261349/5000000000) (-20391597/80000000) hp12 hc12 (by norm_num)
  have hi12 : (1140431977/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1179620669/10000000000) := imul_nn (1140431977/10000000000) (1179620669/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (15751001/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (20970757/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3532632143/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35735296033/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13 : (2934913/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2946943/1048576) := imul_nn (2934913/1048576) (2946943/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (359/128) (6015/1048576) (by norm_num) hx13
  have hc13 : (-1891356987/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-588669037/625000000) := cos_encl2 _ (359/128) (isub (-1891356987/2000000000) (-588669037/625000000) (imul_py (-2359455601/2500000000) (-9437667123/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-18962531/10000000000) (18962531/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3251485137/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (839954213/2500000000) := sin_encl2 _ (359/128) (iadd (3251485137/10000000000) (839954213/2500000000) (imul_nn (16528119/50000000) (3305678189/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-54138663/10000000000) (54138663/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2570806597/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-5069851/20000000) := imul_px (-2570806597/10000000000) (-5069851/20000000) hp13 hc13 (by norm_num)
  have hi13 : (875096199/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (114169871/1250000000) := imul_nn (875096199/10000000000) (114169871/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1940766557/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-29727753/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36201417629/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36648655001/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14 : (3019753/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3032087/1048576) := imul_nn (3019753/1048576) (3032087/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2955/1024) (6167/1048576) (by norm_num) hx14
  have hc14 : (-387574717/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4829716573/5000000000) := cos_encl2 _ (2955/1024) (isub (-387574717/400000000) (-4829716573/5000000000) (imul_py (-2418621049/2500000000) (-15478907/16000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-14883729/10000000000) (14883729/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2473740417/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1293790729/5000000000) := sin_encl2 _ (2955/1024) (iadd (2473740417/10000000000) (1293790729/5000000000) (imul_nn (2530639053/10000000000) (1265341411/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-14224659/2500000000) (14224659/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1268374603/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1251486461/5000000000) := imul_px (-1268374603/5000000000) (-1251486461/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (641000893/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (169362059/2500000000) := imul_nn (641000893/10000000000) (169362059/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-4477515763/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-997340143/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18421209261/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37326103237/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (973964983/5000000000) (220377729/1000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (502625573/125000000) (40898327961/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8878622221/2500000000) (-8760405227/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3321743461/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8060484343/10000000000) := iadd (3321743461/5000000000) (8060484343/10000000000) (iadd (21078987903/5000000000) (43102105251/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2453014007/5000000000) (-4354013061/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18371441437/10000000000) (-2248682771/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (4487006251/5000000000) (1185534413/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (71983177/200000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2521707937/5000000000) := isub (71983177/200000000) (2521707937/5000000000) (isub (6541717077/5000000000) (1752178547/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3321743461/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (71983177/200000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (131/256) (561/512) (4392401/16777216) (3321743461/5000000000) (71983177/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5072637817/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5102519329/10000000000) := imul_nn (5072637817/10000000000) (5102519329/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1199832899/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (603673297/1250000000) := imul_nn (1199832899/2500000000) (603673297/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15072637817/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15102519329/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1199832899/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (603673297/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1018299333/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (518201573/2500000000) := imul_nn (1018299333/5000000000) (518201573/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2643320671/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5320029547/10000000000) := imul_nn (2643320671/5000000000) (5320029547/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17109236483/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17175325621/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5042986469/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10149415923/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (252260713/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (17757423/625000000) := imul_nn (252260713/10000000000) (17757423/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4884691877/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2456455259/5000000000) := imul_nn (4884691877/10000000000) (2456455259/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4340374299/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17459444389/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2994132963/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15062326441/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-840334093/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-100419197/1250000000) := imul_px (-840334093/10000000000) (-100419197/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (535047291/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (539188529/1250000000) := imul_nn (535047291/1250000000) (539188529/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (16521163103/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16656090813/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19251043143/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19375834673/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1529527889/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1489929539/10000000000) := imul_px (-1529527889/10000000000) (-1489929539/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1833861783/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3705440643/10000000000) := imul_nn (1833861783/5000000000) (3705440643/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7495817607/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7583080637/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22918766709/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5770318829/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-6145791/31250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-962768151/5000000000) := imul_px (-6145791/31250000) (-962768151/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3103801313/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3143963871/10000000000) := imul_nn (3103801313/10000000000) (3143963871/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6512491047/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3310156243/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13011284011/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26225239187/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-560745167/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1100591141/5000000000) := imul_px (-560745167/2500000000) (-1100591141/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1300361077/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (264215449/1000000000) := imul_nn (1300361077/5000000000) (264215449/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (5391000713/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1103944269/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (447238909/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28867393677/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1206065963/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2370808703/10000000000) := imul_px (-1206065963/5000000000) (-2370808703/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (134840257/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1099483873/5000000000) := imul_nn (134840257/625000000) (1099483873/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (16739739/20000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8668633987/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1923795893/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31066361423/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2507877173/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1233767207/5000000000) := imul_px (-2507877173/10000000000) (-1233767207/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1768773411/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (361965041/2000000000) := imul_nn (1768773411/10000000000) (361965041/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5861992327/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6201099573/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32549507699/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8219046657/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2552498121/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2513344787/10000000000) := imul_px (-2552498121/10000000000) (-2513344787/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (714220201/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1468940573/10000000000) := imul_nn (714220201/5000000000) (1468940573/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1654747103/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1843877393/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33977948101/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34345127201/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2561537707/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2524327429/10000000000) := imul_px (-2561537707/10000000000) (-2524327429/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (564707849/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1168225907/10000000000) := imul_nn (564707849/5000000000) (1168225907/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (747956499/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1163427357/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35107363799/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8878338277/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-113615953/2000000000) (-362291429/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38316396271/10000000000) (1945604599/500000000) hT hI12 (by norm_num)
  have e3 := icmul (-7684613121/2500000000) (-7572982287/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3504932011/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8257871403/10000000000) := iadd (3504932011/5000000000) (8257871403/10000000000) (iadd (18874158253/5000000000) (38549800551/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (816324397/10000000000) (1274770991/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-135472691/78125000) (-850256467/500000000) hM hI12 (by norm_num)
  have f3 := icmul (1694123547/1250000000) (3504677721/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3802742853/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5062287063/10000000000) := isub (3802742853/10000000000) (5062287063/10000000000) (isub (17821453737/10000000000) (18615275439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3504932011/5000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3802742853/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (131/256) (33/64) (561/512) (588021/2097152) (3504932011/5000000000) (3802742853/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5071985079/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1020486093/2000000000) := imul_nn (5071985079/10000000000) (1020486093/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4827024441/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2428824461/5000000000) := imul_nn (4827024441/10000000000) (2428824461/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15071985079/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3020486093/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4827024441/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2428824461/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt77.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2020220669/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2568491/12500000) := imul_nn (2020220669/10000000000) (2568491/12500000) hp3 hc3 (by norm_num)
  have hi3 : (531976713/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2676272323/5000000000) := imul_nn (531976713/1000000000) (2676272323/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4273051437/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3431444653/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10146791571/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (319068549/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1802543/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (64060791/2500000000) := imul_nn (1802543/80000000) (64060791/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4912820359/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4940973449/10000000000) := imul_nn (4912820359/10000000000) (4940973449/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17317523623/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17413466429/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1505961193/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15151167017/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-109627951/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-168064739/2000000000) := imul_px (-109627951/1250000000) (-168064739/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2150585243/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4334570847/10000000000) := imul_nn (2150585243/5000000000) (4334570847/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3288100003/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8286571367/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1210048901/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2435717233/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-49053221/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1528877361/10000000000) := imul_px (-49053221/312500000) (-1528877361/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3681245169/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3719724609/10000000000) := imul_nn (3681245169/10000000000) (3719724609/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14870796943/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15044265373/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4608405517/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23205462473/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1003970669/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-196606741/1000000000) := imul_px (-1003970669/5000000000) (-196606741/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (777732469/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3151737411/10000000000) := imul_nn (777732469/2500000000) (3151737411/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2572571121/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13078197963/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26152957461/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6589299971/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1142401641/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1120943957/5000000000) := imul_px (-1142401641/5000000000) (-1120943957/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2601788117/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1322134537/5000000000) := imul_nn (2601788117/10000000000) (1322134537/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10578052323/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10836310049/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14377372789/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14500734479/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2453335267/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2411388327/10000000000) := imul_px (-2453335267/10000000000) (-2411388327/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1076699083/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2195623749/10000000000) := imul_nn (1076699083/5000000000) (2195623749/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7934294/9765625) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4212460861/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (241469873/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31197092707/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2548003381/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1253690971/5000000000) := imul_px (-2548003381/10000000000) (-1253690971/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (88008833/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1801557831/10000000000) := imul_nn (88008833/500000000) (1801557831/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (223068547/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (295876989/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8167080101/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16499325269/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2591377581/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2551855661/10000000000) := imul_px (-2591377581/10000000000) (-2551855661/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (88469391/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1456553111/10000000000) := imul_nn (88469391/625000000) (1456553111/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1492668047/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3365684119/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1704191533/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34455203649/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-324833733/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-640356349/2500000000) := imul_px (-324833733/1250000000) (-640356349/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (1113017521/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (575868103/5000000000) := imul_nn (1113017521/10000000000) (575868103/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (38666623/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (804258723/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35196848181/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7121387971/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13 : (2946909/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958499/1048576) := imul_nn (2946909/1048576) (2958499/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5767/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-593252053/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1182065503/1250000000) := cos_encl2 _ (5767/2048) (isub (-593252053/625000000) (-1182065503/1250000000) (imul_py (-473717539/500000000) (-2368551523/2500000000) pt87.1 hd13.1 (by norm_num)) (imul_px (-4420517/2500000000) (4420517/2500000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1573535761/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (406480149/1250000000) := sin_encl2 _ (5767/2048) (iadd (1573535761/5000000000) (406480149/1250000000) (imul_nn (1599715963/5000000000) (799870197/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-13090101/2500000000) (13090101/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2580388667/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2545104123/10000000000) := imul_px (-2580388667/10000000000) (-2545104123/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (846994591/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (442003009/5000000000) := imul_nn (846994591/10000000000) (442003009/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2193722437/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-8704227/50000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9010960693/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36490945873/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14 : (1516043/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1522165/524288) := imul_nn (1516043/524288) (1522165/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2967/1024) (3061/524288) (by norm_num) hx14
  have hc14 : (-242939697/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4844599039/5000000000) := cos_encl2 _ (2967/1024) (isub (-242939697/250000000) (-4844599039/5000000000) (imul_py (-970347567/1000000000) (-606456893/625000000) pt88.1 hd14.1 (by norm_num)) (imul_px (-1411221/1000000000) (1411221/1000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (18883559/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (494758301/2000000000) := sin_encl2 _ (2967/1024) (iadd (18883559/80000000) (494758301/2000000000) (imul_nn (2417097591/10000000000) (2417138789/10000000000) pt88.2 hd14.1 (by norm_num)) (imul_nx (-14163179/2500000000) (14163179/2500000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1272068701/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-100427427/400000000) := imul_px (-1272068701/5000000000) (-100427427/400000000) hp14 hc14 (by norm_num)
  have hi14 : (611643511/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (647657173/10000000000) := imul_nn (611643511/10000000000) (647657173/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4737859839/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-170061243/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36655486283/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18569301523/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2075942907/10000000000) (233191539/1000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (10040882717/2500000000) (40852463351/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8904480907/2500000000) (-702991989/200000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6621550147/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8034779291/10000000000) := iadd (6621550147/10000000000) (8034779291/10000000000) (iadd (1689578951/400000000) (43184378741/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5211645823/10000000000) (-1164603971/2500000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18279156187/10000000000) (-17898186661/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (4281504577/5000000000) (4533600211/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (28276097/78125000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5057731149/10000000000) := isub (28276097/78125000) (5057731149/10000000000) (isub (6343270419/5000000000) (13620740303/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6621550147/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (28276097/78125000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (131/256) (11/10) (4392401/16777216) (6621550147/10000000000) (28276097/78125000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt76.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt76.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt76.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt76.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (632283847/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5088633961/10000000000) := imul_nn (632283847/1250000000) (5088633961/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (962794499/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (968902857/2000000000) := imul_nn (962794499/2000000000) (968902857/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1882283847/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15088633961/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (962794499/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (968902857/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt77.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt77.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt77.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt77.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (251446189/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2045993623/10000000000) := imul_nn (251446189/1250000000) (2045993623/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (264849319/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2664811803/5000000000) := imul_nn (264849319/500000000) (2664811803/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (533432509/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (66932139/39062500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (80887671/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10174137891/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (56025259/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (254859283/10000000000) := imul_nn (56025259/2500000000) (254859283/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4886288457/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (307143059/625000000) := imul_nn (4886288457/10000000000) (307143059/625000000) hp4 hs4 (by norm_num)
  have hS4 : (4323485331/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17389486867/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3749311833/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3017685367/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-871527157/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-835057243/10000000000) := imul_px (-871527157/10000000000) (-835057243/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4274214317/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4307405379/10000000000) := imul_nn (4274214317/10000000000) (4307405379/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16422414167/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2069303703/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19271461649/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9697916107/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-311750999/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1518214121/10000000000) := imul_px (-311750999/2000000000) (-1518214121/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3655570121/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (923445239/2500000000) := imul_nn (3655570121/10000000000) (923445239/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3715914793/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15036215503/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2292703177/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2308961317/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt81.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt81.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt81.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt81.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-124546017/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-121948731/625000000) := imul_px (-124546017/625000000) (-121948731/625000000) hp7 hc7 (by norm_num)
  have hi7 : (771843221/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (781967747/2500000000) := imul_nn (771843221/2500000000) (781967747/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (128709229/100000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13085035807/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13007202327/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13108742079/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt82.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-453263901/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2223751321/10000000000) := imul_px (-453263901/2000000000) (-2223751321/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (322592497/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2622877263/10000000000) := imul_nn (322592497/1250000000) (2622877263/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2120920679/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5430642243/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2859514463/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28840361421/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-60809219/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-478156013/2000000000) := imul_px (-60809219/250000000) (-478156013/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (426998949/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2176859677/10000000000) := imul_nn (426998949/2000000000) (2176859677/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1634446927/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8470504421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (49168223/16000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15508610549/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt84.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt84.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt84.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt84.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1262594241/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2484930369/10000000000) := imul_px (-1262594241/5000000000) (-2484930369/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (348883141/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (446356657/2500000000) := imul_nn (348883141/2000000000) (446356657/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (5647046153/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1496393513/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (811863877/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16401323863/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt85.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-51344367/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-12640323/50000000) := imul_px (-51344367/200000000) (-12640323/50000000) hp11 hc11 (by norm_num)
  have hi11 : (87644587/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (180371721/1250000000) := imul_nn (87644587/625000000) (180371721/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3079827803/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (864377363/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4234608559/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17122810747/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt86.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt86.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt86.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt86.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-514713507/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-39635667/156250000) := imul_px (-514713507/2000000000) (-39635667/156250000) hp12 hc12 (by norm_num)
  have hi12 : (1102266059/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (570305399/5000000000) := imul_nn (1102266059/10000000000) (570305399/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (126565067/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (230206691/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34979134531/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8846558073/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13 : (2946909/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958499/1048576) := imul_nn (2946909/1048576) (2958499/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5767/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-593252053/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1182065503/1250000000) := cos_encl2 _ (5767/2048) (isub (-593252053/625000000) (-1182065503/1250000000) (imul_py (-473717539/500000000) (-2368551523/2500000000) pt87.1 hd13.1 (by norm_num)) (imul_px (-4420517/2500000000) (4420517/2500000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1573535761/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (406480149/1250000000) := sin_encl2 _ (5767/2048) (iadd (1573535761/5000000000) (406480149/1250000000) (imul_nn (1599715963/5000000000) (799870197/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-13090101/2500000000) (13090101/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-510932741/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1259865647/5000000000) := imul_px (-510932741/2000000000) (-1259865647/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (419275337/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (218798249/2500000000) := imul_nn (419275337/5000000000) (218798249/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2048403437/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-159890453/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7163537041/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4532678161/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (774469381/10000000000) (1000196991/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39245549609/10000000000) (39887567817/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6642125633/2000000000) (-16378253411/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (272375633/400000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4065628993/5000000000) := iadd (272375633/400000000) (4065628993/5000000000) (iadd (4002001899/1000000000) (5110970601/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2253243781/10000000000) (-175192469/1000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17705774067/10000000000) (-17349191271/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (5450579381/5000000000) (2844377237/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1859219271/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1010538123/2000000000) := isub (1859219271/5000000000) (1010538123/2000000000) (isub (1509594749/1000000000) (15953849377/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (272375633/400000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1859219271/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (131/256) (33/64) (11/10) (4515381/16777216) (272375633/400000000) (1859219271/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (561/512) with g2 | g2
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
    rcases le_total t (561/512) with g5 | g5
    · 
      rcases le_total σ (131/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (131/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (1397/1280) ≤ |s.im| → |s.im| ≤ (11/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c39
end EM

#print axioms EM.RB_T110_c39.zeta_ne_zero_rect
