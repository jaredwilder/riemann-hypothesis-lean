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

namespace RB_T110_c41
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

theorem pt0 : ((1474643461/2000000000) ≤ Real.cos (1519/2048) ∧ Real.cos (1519/2048) ≤ (3686608653/5000000000)) ∧ ((6755417571/10000000000) ≤ Real.sin (1519/2048) ∧ Real.sin (1519/2048) ≤ (1688854393/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3852727377/10000000000) ≤ Real.cos (2407/2048) ∧ Real.cos (2407/2048) ≤ (1926363689/5000000000)) ∧ ((9228027511/10000000000) ≤ Real.sin (2407/2048) ∧ Real.sin (2407/2048) ≤ (1153503439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((174573337/2000000000) ≤ Real.cos (1519/1024) ∧ Real.cos (1519/1024) ≤ (436433343/5000000000)) ∧ ((2490458087/2500000000) ≤ Real.sin (1519/1024) ∧ Real.sin (1519/1024) ≤ (9961832349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-753971157/5000000000) ≤ Real.cos (3527/2048) ∧ Real.cos (3527/2048) ≤ (-1507942313/10000000000)) ∧ ((4942825861/5000000000) ≤ Real.sin (3527/2048) ∧ Real.sin (3527/2048) ≤ (9885651723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-13254759/39062500) ≤ Real.cos (1963/1024) ∧ Real.cos (1963/1024) ≤ (-3393218303/10000000000)) ∧ ((2351675859/2500000000) ≤ Real.sin (1963/1024) ∧ Real.sin (1963/1024) ≤ (9406703437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4892546469/10000000000) ≤ Real.cos (533/256) ∧ Real.cos (533/256) ≤ (-1223136617/2500000000)) ∧ ((8721409809/10000000000) ≤ Real.sin (533/256) ∧ Real.sin (533/256) ≤ (872140981/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-760271881/1250000000) ≤ Real.cos (1139/512) ∧ Real.cos (1139/512) ≤ (-6082175047/10000000000)) ∧ ((7937704119/10000000000) ≤ Real.sin (1139/512) ∧ Real.sin (1139/512) ≤ (198442603/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1758692373/2500000000) ≤ Real.cos (4815/2048) ∧ Real.cos (4815/2048) ≤ (-7034769491/10000000000)) ∧ ((1776795187/2500000000) ≤ Real.sin (4815/2048) ∧ Real.sin (4815/2048) ≤ (7107180749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7786946609/10000000000) ≤ Real.cos (5045/2048) ∧ Real.cos (5045/2048) ≤ (-486684163/625000000)) ∧ ((3137015401/5000000000) ≤ Real.sin (5045/2048) ∧ Real.sin (5045/2048) ≤ (6274030803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((7333508437/10000000000) ≤ Real.cos (1531/2048) ∧ Real.cos (1531/2048) ≤ (3666754219/5000000000)) ∧ ((1359700761/2000000000) ≤ Real.sin (1531/2048) ∧ Real.sin (1531/2048) ≤ (3399251903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((3762427643/10000000000) ≤ Real.cos (2427/2048) ∧ Real.cos (2427/2048) ≤ (940606911/2500000000)) ∧ ((9265211181/10000000000) ≤ Real.sin (2427/2048) ∧ Real.sin (2427/2048) ≤ (4632605591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((1890173/25000000) ≤ Real.cos (1531/1024) ∧ Real.cos (1531/1024) ≤ (756069201/10000000000)) ∧ ((2492844251/2500000000) ≤ Real.sin (1531/1024) ∧ Real.sin (1531/1024) ≤ (1994275401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-205369071/1250000000) ≤ Real.cos (3555/2048) ∧ Real.cos (3555/2048) ≤ (-1642952567/10000000000)) ∧ ((4932056033/5000000000) ≤ Real.sin (3555/2048) ∧ Real.sin (3555/2048) ≤ (9864112067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-3539777861/10000000000) ≤ Real.cos (1979/1024) ∧ Real.cos (1979/1024) ≤ (-176988893/500000000)) ∧ ((4676269151/5000000000) ≤ Real.sin (1979/1024) ∧ Real.sin (1979/1024) ≤ (9352538303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-5036654641/10000000000) ≤ Real.cos (2149/1024) ∧ Real.cos (2149/1024) ≤ (-62958183/125000000)) ∧ ((8638987789/10000000000) ≤ Real.sin (2149/1024) ∧ Real.sin (2149/1024) ≤ (863898779/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-3112290233/5000000000) ≤ Real.cos (4593/2048) ∧ Real.cos (4593/2048) ≤ (-1244916093/2000000000)) ∧ ((7826531673/10000000000) ≤ Real.sin (4593/2048) ∧ Real.sin (4593/2048) ≤ (3913265837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-3582711263/5000000000) ≤ Real.cos (4853/2048) ∧ Real.cos (4853/2048) ≤ (-286616901/400000000)) ∧ ((3487718453/5000000000) ≤ Real.sin (4853/2048) ∧ Real.sin (4853/2048) ≤ (6975436907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-1582196199/2000000000) ≤ Real.cos (2543/1024) ∧ Real.cos (2543/1024) ≤ (-3955490497/5000000000)) ∧ ((3058446489/5000000000) ≤ Real.sin (2543/1024) ∧ Real.sin (2543/1024) ≤ (6116892979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-2123887573/2500000000) ≤ Real.cos (331/128) ∧ Real.cos (331/128) ≤ (-8495550291/10000000000)) ∧ ((5275000023/10000000000) ≤ Real.sin (331/128) ∧ Real.sin (331/128) ≤ (659375003/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9303319341/10000000000) ≤ Real.cos (5665/2048) ∧ Real.cos (5665/2048) ≤ (-465165967/500000000)) ∧ ((1833592733/5000000000) ≤ Real.sin (5665/2048) ∧ Real.sin (5665/2048) ≤ (3667185467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390471/524288) := imul_nn (387257/524288) (390471/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1519/2048) (1607/524288) (by norm_num) hx2
  have hc2 : (229764893/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393923399/10000000000) := cos_encl2 _ (1519/2048) (isub (229764893/312500000) (7393923399/10000000000) (imul_nn (7373182669/10000000000) (3686608653/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20706093/10000000000) (20706093/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (168319653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6778017289/10000000000) := sin_encl2 _ (1519/2048) (iadd (168319653/250000000) (6778017289/10000000000) (imul_nn (6755385837/10000000000) (1688854393/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22599717/10000000000) (22599717/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5060105391/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (319766433/625000000) := imul_nn (5060105391/10000000000) (319766433/625000000) hp2 hc2 (by norm_num)
  have hi2 : (4633623377/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4690083561/10000000000) := imul_nn (4633623377/10000000000) (4690083561/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15060105391/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (944766433/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4633623377/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4690083561/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1227291/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1227291/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2407/2048) (5093/1048576) (by norm_num) hx3
  have hc3 : (1903930409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (974387123/2500000000) := cos_encl2 _ (2407/2048) (isub (1903930409/5000000000) (974387123/2500000000) (imul_nn (963170483/2500000000) (1926363689/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22410557/5000000000) (22410557/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (230230143/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9246740453/10000000000) := sin_encl2 _ (2407/2048) (iadd (230230143/250000000) (9246740453/10000000000) (imul_nn (9227918661/10000000000) (1153503439/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18712941/10000000000) (18712941/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2106118247/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (271788451/1250000000) := imul_nn (2106118247/10000000000) (271788451/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (636698567/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (257921847/500000000) := imul_nn (636698567/1250000000) (257921847/500000000) hp3 hs3 (by norm_num)
  have hS3 : (8583111819/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2161321317/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9727211913/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9848520501/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561883/1048576) := imul_nn (1549029/1048576) (1561883/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1519/1024) (6427/1048576) (by norm_num) hx4
  have hc4 : (40589579/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (186785079/2000000000) := cos_encl2 _ (1519/1024) (isub (40589579/500000000) (186785079/2000000000) (imul_nn (872850289/10000000000) (436433343/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61058709/10000000000) (61058709/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295193/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9967182381/10000000000) := sin_encl2 _ (1519/1024) (iadd (9956295193/10000000000) (9967182381/10000000000) (imul_nn (398465809/400000000) (9961832349/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-334377/625000000) (334377/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (4806251/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (111791287/2500000000) := imul_nn (4806251/125000000) (111791287/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4715737881/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (954460947/2000000000) := imul_nn (4715737881/10000000000) (954460947/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (8775361859/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4434433921/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7221474897/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3655206309/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813281/1048576) := imul_nn (1798367/1048576) (1813281/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3527/2048) (7457/1048576) (by norm_num) hx5
  have hc5 : (-315648923/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-35940047/250000000) := cos_encl2 _ (3527/2048) (isub (-315648923/2000000000) (-35940047/250000000) (imul_py (-753971157/5000000000) (-1507904181/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70302301/10000000000) (70302301/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1974935587/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (989637553/1000000000) := sin_encl2 _ (3527/2048) (iadd (1974935587/2000000000) (989637553/1000000000) (imul_nn (4942700871/5000000000) (9885651723/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-10723807/10000000000) (10723807/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-335595893/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-603740029/10000000000) := imul_px (-335595893/5000000000) (-603740029/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2073501167/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4208704973/10000000000) := imul_nn (2073501167/5000000000) (4208704973/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4219882983/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3426799131/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (145234001/78125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18829530209/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1000993/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1009119/524288) := imul_nn (1000993/524288) (1009119/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1963/1024) (4063/524288) (by norm_num) hx6
  have hc6 : (-1733058047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1660109311/5000000000) := cos_encl2 _ (1963/1024) (isub (-1733058047/5000000000) (-1660109311/5000000000) (imul_py (-13254759/39062500) (-848279103/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7289779/1000000000) (7289779/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1172515629/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4716499689/5000000000) := sin_encl2 _ (1963/1024) (iadd (1172515629/1250000000) (4716499689/5000000000) (imul_nn (9406420973/10000000000) (9406703437/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-26295941/10000000000) (26295941/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1337982507/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-315961627/2500000000) := imul_px (-1337982507/10000000000) (-315961627/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3570559537/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1820652831/5000000000) := imul_nn (3570559537/10000000000) (1820652831/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (621661977/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15870149147/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4432102333/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22470835871/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1087169/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095999/524288) := imul_nn (1087169/524288) (1095999/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (533/256) (4415/524288) (by norm_num) hx7
  have hc7 : (-198639559/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4818930491/10000000000) := cos_encl2 _ (533/256) (isub (-198639559/400000000) (-4818930491/10000000000) (imul_py (-4892546469/10000000000) (-4892372997/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36721253/5000000000) (36721253/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (108498759/125000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8762609671/10000000000) := sin_encl2 _ (533/256) (iadd (108498759/125000000) (8762609671/10000000000) (imul_nn (8721100581/10000000000) (872140981/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-41199861/10000000000) (41199861/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1766231273/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1688067397/10000000000) := imul_px (-1766231273/10000000000) (-1688067397/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (30405621/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (779139629/2500000000) := imul_nn (30405621/100000000) (779139629/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1721914769/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (56728327/40000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5040214753/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25587394387/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2323061/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342283/1048576) := imul_nn (2323061/1048576) (2342283/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1139/512) (9611/1048576) (by norm_num) hx8
  have hc8 : (-615493017/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6009164439/10000000000) := cos_encl2 _ (1139/512) (isub (-615493017/1000000000) (-6009164439/10000000000) (imul_py (-760271881/1250000000) (-6081919561/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36377561/5000000000) (36377561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7881622909/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7993451901/10000000000) := sin_encl2 _ (1139/512) (iadd (7881622909/10000000000) (7993451901/10000000000) (imul_nn (793737069/1000000000) (198442603/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-55747781/10000000000) (55747781/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2039185721/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1958808371/10000000000) := imul_px (-2039185721/10000000000) (-1958808371/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1284586991/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2648305103/10000000000) := imul_nn (1284586991/5000000000) (2648305103/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11736132431/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12223273379/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27770247747/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2823569949/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237703/524288) := imul_nn (1227577/524288) (1237703/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4815/2048) (5063/524288) (by norm_num) hx9
  have hc9 : (-710340287/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-217681503/312500000) := cos_encl2 _ (4815/2048) (isub (-710340287/1000000000) (-217681503/312500000) (imul_py (-1758692373/2500000000) (-3517220737/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34316689/5000000000) (34316689/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1407783049/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587557429/5000000000) := sin_encl2 _ (4815/2048) (iadd (1407783049/2000000000) (3587557429/5000000000) (imul_nn (3553424677/5000000000) (7107180749/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-67934109/10000000000) (67934109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2210676939/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-266369807/1250000000) := imul_px (-2210676939/10000000000) (-266369807/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2153323169/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2232994699/10000000000) := imul_nn (2153323169/10000000000) (2232994699/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2381363873/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10092314923/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7480892729/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30468694189/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (80389/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (81051/32768) := imul_nn (80389/32768) (81051/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5045/2048) (331/32768) (by norm_num) hx10
  have hc10 : (-245322581/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1930793337/2500000000) := cos_encl2 _ (5045/2048) (isub (-245322581/312500000) (-1930793337/2500000000) (imul_py (-7786946609/10000000000) (-7786549331/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-63375983/10000000000) (63375983/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1548763071/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (635268923/1000000000) := sin_encl2 _ (5045/2048) (iadd (1548763071/2500000000) (635268923/1000000000) (imul_nn (6273710711/10000000000) (6274030803/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-78658427/10000000000) (78658427/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-92405469/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2232199911/10000000000) := imul_px (-92405469/400000000) (-2232199911/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (895266397/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (934711951/5000000000) := imul_nn (895266397/5000000000) (934711951/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (7215318767/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1965028753/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3171410371/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32338118091/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-230276807/625000000) (-1662905497/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (6759068353/2000000000) (17369106397/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-92405469/40000000) (-2232199911/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7009545603/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (909040269/1000000000) := iadd (7009545603/10000000000) (909040269/1000000000) (iadd (30110912853/10000000000) (157062009/50000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7688824061/10000000000) (2110870731/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1894811607/1250000000) (-7309109839/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (895266397/500000000) (934711951/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3612804719/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (35604049/62500000) := isub (3612804719/10000000000) (35604049/62500000) (isub (22307043739/10000000000) (1180098789/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7009545603/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3612804719/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (17/32) (69/128) (275/256) (4937079/16777216) (7009545603/10000000000) (3612804719/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390471/524288) := imul_nn (387257/524288) (390471/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1519/2048) (1607/524288) (by norm_num) hx2
  have hc2 : (229764893/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393923399/10000000000) := cos_encl2 _ (1519/2048) (isub (229764893/312500000) (7393923399/10000000000) (imul_nn (7373182669/10000000000) (3686608653/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20706093/10000000000) (20706093/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (168319653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6778017289/10000000000) := sin_encl2 _ (1519/2048) (iadd (168319653/250000000) (6778017289/10000000000) (imul_nn (6755385837/10000000000) (1688854393/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22599717/10000000000) (22599717/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (100655559/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2544316019/5000000000) := imul_nn (100655559/200000000) (2544316019/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4608599181/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (932950859/2000000000) := imul_nn (4608599181/10000000000) (932950859/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (300655559/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7544316019/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4608599181/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (932950859/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1227291/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1227291/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2407/2048) (5093/1048576) (by norm_num) hx3
  have hc3 : (1903930409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (974387123/2500000000) := cos_encl2 _ (2407/2048) (isub (1903930409/5000000000) (974387123/2500000000) (imul_nn (963170483/2500000000) (1926363689/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22410557/5000000000) (22410557/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (230230143/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9246740453/10000000000) := sin_encl2 _ (2407/2048) (iadd (230230143/250000000) (9246740453/10000000000) (imul_nn (9227918661/10000000000) (1153503439/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18712941/10000000000) (18712941/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2088119147/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (538931359/2500000000) := imul_nn (2088119147/10000000000) (538931359/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1262514553/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5114351659/10000000000) := imul_nn (1262514553/2500000000) (5114351659/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17120897097/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8622178737/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9658657393/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4889552977/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561883/1048576) := imul_nn (1549029/1048576) (1561883/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1519/1024) (6427/1048576) (by norm_num) hx4
  have hc4 : (40589579/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (186785079/2000000000) := cos_encl2 _ (1519/1024) (isub (40589579/500000000) (186785079/2000000000) (imul_nn (872850289/10000000000) (436433343/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61058709/10000000000) (61058709/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295193/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9967182381/10000000000) := sin_encl2 _ (1519/1024) (iadd (9956295193/10000000000) (9967182381/10000000000) (imul_nn (398465809/400000000) (9961832349/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-334377/625000000) (334377/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2377239/62500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (442348289/10000000000) := imul_nn (2377239/62500000) (442348289/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4664939887/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4720897501/10000000000) := imul_nn (4664939887/10000000000) (4720897501/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17501255337/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17686705763/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (89522483/62500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2900000691/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813281/1048576) := imul_nn (1798367/1048576) (1813281/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3527/2048) (7457/1048576) (by norm_num) hx5
  have hc5 : (-315648923/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-35940047/250000000) := cos_encl2 _ (3527/2048) (isub (-315648923/2000000000) (-35940047/250000000) (imul_py (-753971157/5000000000) (-1507904181/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70302301/10000000000) (70302301/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1974935587/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (989637553/1000000000) := sin_encl2 _ (3527/2048) (iadd (1974935587/2000000000) (989637553/1000000000) (imul_nn (4942700871/5000000000) (9885651723/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-10723807/10000000000) (10723807/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-82850661/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-596196251/10000000000) := imul_px (-82850661/1250000000) (-596196251/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4095185221/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2078058739/5000000000) := imul_nn (4095185221/10000000000) (2078058739/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16838450049/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2136313689/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18418782501/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18656120933/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (1000993/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1009119/524288) := imul_nn (1000993/524288) (1009119/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1963/1024) (4063/524288) (by norm_num) hx6
  have hc6 : (-1733058047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1660109311/5000000000) := cos_encl2 _ (1963/1024) (isub (-1733058047/5000000000) (-1660109311/5000000000) (imul_py (-13254759/39062500) (-848279103/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7289779/1000000000) (7289779/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1172515629/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4716499689/5000000000) := sin_encl2 _ (1963/1024) (iadd (1172515629/1250000000) (4716499689/5000000000) (imul_nn (9406420973/10000000000) (9406703437/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-26295941/10000000000) (26295941/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1319383647/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1246278291/10000000000) := imul_px (-1319383647/10000000000) (-1246278291/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (44011583/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1795344527/5000000000) := imul_nn (44011583/125000000) (1795344527/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7759533201/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15844231221/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21939709141/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22246809987/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (1087169/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095999/524288) := imul_nn (1087169/524288) (1095999/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (533/256) (4415/524288) (by norm_num) hx7
  have hc7 : (-198639559/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4818930491/10000000000) := cos_encl2 _ (533/256) (isub (-198639559/400000000) (-4818930491/10000000000) (imul_py (-4892546469/10000000000) (-4892372997/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36721253/5000000000) (36721253/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (108498759/125000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8762609671/10000000000) := sin_encl2 _ (533/256) (iadd (108498759/125000000) (8762609671/10000000000) (imul_nn (8721100581/10000000000) (872140981/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-41199861/10000000000) (41199861/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-108723959/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1662598943/10000000000) := imul_px (-108723959/625000000) (-1662598943/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1497344047/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (306953759/1000000000) := imul_nn (1497344047/5000000000) (306953759/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (6889741529/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7090816139/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4986879447/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25316347577/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (2323061/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342283/1048576) := imul_nn (2323061/1048576) (2342283/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1139/512) (9611/1048576) (by norm_num) hx8
  have hc8 : (-615493017/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6009164439/10000000000) := cos_encl2 _ (1139/512) (isub (-615493017/1000000000) (-6009164439/10000000000) (imul_py (-760271881/1250000000) (-6081919561/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36377561/5000000000) (36377561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7881622909/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7993451901/10000000000) := sin_encl2 _ (1139/512) (iadd (7881622909/10000000000) (7993451901/10000000000) (imul_nn (793737069/1000000000) (198442603/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-55747781/10000000000) (55747781/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1003162743/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-963621601/5000000000) := imul_px (-1003162743/5000000000) (-963621601/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (631943273/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2605629281/10000000000) := imul_nn (631943273/2500000000) (2605629281/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2943289393/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3063597269/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27462170327/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13960988429/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1129701493/2000000000) (-666839003/1250000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14632187627/5000000000) (14997155539/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1003162743/625000000) (-963621601/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7565263901/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4620826719/5000000000) := iadd (7565263901/10000000000) (4620826719/5000000000) (iadd (23615867789/10000000000) (12329799527/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12545771037/10000000000) (3290973629/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-100549111/78125000) (-12443795929/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (631943273/312500000) (2605629281/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2072266359/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1452998997/2500000000) := isub (2072266359/5000000000) (1452998997/2500000000) (isub (12494783483/5000000000) (6508545181/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7565263901/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2072266359/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (69/128) (35/64) (275/256) (5468877/16777216) (7565263901/10000000000) (2072266359/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (12199/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12199/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1531/2048) (49/16384) (by norm_num) hx2
  have hc2 : (9141429/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3676920439/5000000000) := cos_encl2 _ (1531/2048) (isub (9141429/12500000) (3676920439/5000000000) (imul_nn (183336891/250000000) (3666754219/5000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-508311/250000000) (508311/250000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (677654091/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (852554537/1250000000) := sin_encl2 _ (1531/2048) (iadd (677654091/1000000000) (852554537/1250000000) (imul_nn (33992367/50000000) (3399251903/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-2193249/1000000000) (2193249/1000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5033035461/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (636065953/1250000000) := imul_nn (5033035461/10000000000) (636065953/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4663736203/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4719435609/10000000000) := imul_nn (4663736203/10000000000) (4719435609/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15033035461/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1886065953/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4663736203/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4719435609/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (311943/262144) := imul_nn (309369/262144) (311943/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2427/2048) (1287/262144) (by norm_num) hx3
  have hc3 : (1858447301/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807915341/10000000000) := cos_encl2 _ (2427/2048) (isub (1858447301/5000000000) (3807915341/10000000000) (imul_nn (3762382299/10000000000) (940606911/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-45487697/10000000000) (45487697/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623313911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9283682879/10000000000) := sin_encl2 _ (2427/2048) (iadd (4623313911/5000000000) (9283682879/10000000000) (imul_nn (9265099519/10000000000) (4632605591/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-18471697/10000000000) (18471697/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2055805061/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2124304371/10000000000) := imul_nn (2055805061/10000000000) (2124304371/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2557143303/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2589522921/5000000000) := imul_nn (2557143303/5000000000) (2589522921/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8544420261/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3442566399/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9778022809/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9898481451/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1561473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1561473/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1531/1024) (6271/1048576) (by norm_num) hx4
  have hc4 : (348210971/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (407851469/5000000000) := cos_encl2 _ (1531/1024) (isub (348210971/5000000000) (407851469/5000000000) (imul_nn (756055679/10000000000) (756069201/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-59633737/10000000000) (59633737/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4983338509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975898671/10000000000) := sin_encl2 _ (1531/1024) (iadd (4983338509/5000000000) (9975898671/10000000000) (imul_nn (2492799671/2500000000) (1994275401/2000000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-2260833/5000000000) (2260833/5000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (164927981/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (15622401/400000000) := imul_nn (164927981/5000000000) (15622401/400000000) hp4 hc4 (by norm_num)
  have hi4 : (73760237/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (477647811/1000000000) := imul_nn (73760237/156250000) (477647811/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (4354674121/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (880169601/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14498677977/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14674959561/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913725/524288) := imul_nn (906435/524288) (913725/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3555/2048) (3645/524288) (by norm_num) hx5
  have hc5 : (-855765347/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314866947/2000000000) := cos_encl2 _ (3555/2048) (isub (-855765347/5000000000) (-314866947/2000000000) (imul_py (-205369071/1250000000) (-1642912861/10000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-34289063/5000000000) (34289063/5000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4926225701/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9875534343/10000000000) := sin_encl2 _ (3555/2048) (iadd (4926225701/5000000000) (9875534343/10000000000) (imul_nn (4931936839/5000000000) (9864112067/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-2855569/2500000000) (2855569/2500000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-45492209/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-66116281/1000000000) := imul_px (-45492209/625000000) (-66116281/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2068834003/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4199841687/10000000000) := imul_nn (2068834003/5000000000) (4199841687/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (834541057/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1694222921/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18636345983/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (589837539/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034755/1048576) := imul_nn (2018237/1048576) (2034755/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1979/1024) (8259/1048576) (by norm_num) hx6
  have hc6 : (-1806721079/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466003763/10000000000) := cos_encl2 _ (1979/1024) (isub (-1806721079/5000000000) (-3466003763/10000000000) (imul_py (-3539777861/10000000000) (-176983403/500000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-73664297/10000000000) (73664297/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (582772969/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2345104749/2500000000) := sin_encl2 _ (1979/1024) (iadd (582772969/625000000) (2345104749/2500000000) (imul_nn (9352248197/10000000000) (9352538303/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-27880693/10000000000) (27880693/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1394852991/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-659669927/5000000000) := imul_px (-1394852991/10000000000) (-659669927/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1774667673/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3621008699/10000000000) := imul_nn (1774667673/5000000000) (3621008699/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15295968149/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3905722339/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22185681329/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22495809947/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2191743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209409/1048576) := imul_nn (2191743/1048576) (2209409/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2149/1024) (8833/1048576) (by norm_num) hx7
  have hc7 : (-319339237/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4963702787/10000000000) := cos_encl2 _ (2149/1024) (isub (-319339237/625000000) (-4963702787/10000000000) (imul_py (-5036654641/10000000000) (-2518237969/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-72773151/10000000000) (72773151/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8596253477/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2170353897/2500000000) := sin_encl2 _ (2149/1024) (iadd (8596253477/10000000000) (2170353897/2500000000) (imul_nn (345547251/400000000) (863898779/1000000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-21213899/5000000000) (21213899/5000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1817247521/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1738781013/10000000000) := imul_px (-1817247521/10000000000) (-1738781013/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (150563027/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3087680577/10000000000) := imul_nn (150563027/500000000) (3087680577/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3369680157/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13884108343/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25196941869/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6395872631/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1171105/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1171105/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4593/2048) (4703/524288) (by norm_num) hx8
  have hc8 : (-1258957299/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154124003/10000000000) := cos_encl2 _ (4593/2048) (isub (-1258957299/2000000000) (-6154124003/10000000000) (imul_py (-3112290233/5000000000) (-389020627/625000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-70206029/10000000000) (70206029/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7770380679/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (985295973/1250000000) := sin_encl2 _ (4593/2048) (iadd (7770380679/10000000000) (985295973/1250000000) (imul_nn (7826216789/10000000000) (3913265837/5000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-5583611/1000000000) (5583611/1000000000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-83420857/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-401212173/2000000000) := imul_px (-83420857/400000000) (-401212173/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2532912333/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (26115019/100000000) := imul_nn (2532912333/10000000000) (26115019/100000000) hp8 hs8 (by norm_num)
  have hS8 : (11393199203/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5939023739/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13864927101/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3524374053/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1237359/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1237359/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4853/2048) (5009/524288) (by norm_num) hx9
  have hc9 : (-3616032609/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7098452813/10000000000) := cos_encl2 _ (4853/2048) (isub (-3616032609/5000000000) (-7098452813/10000000000) (imul_py (-3582711263/5000000000) (-1433019101/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-16660673/2500000000) (16660673/2500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6906660759/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (440243419/625000000) := sin_encl2 _ (4853/2048) (iadd (6906660759/10000000000) (440243419/625000000) (imul_nn (1743779639/2500000000) (6975436907/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-68457797/10000000000) (68457797/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-562679609/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2171536717/10000000000) := imul_px (-562679609/2500000000) (-2171536717/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1056432143/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2192157177/10000000000) := imul_nn (1056432143/5000000000) (2192157177/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9142480767/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9706510761/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3730339811/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30387149601/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614433/1048576) := imul_nn (2593631/1048576) (2614433/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2543/1024) (10401/1048576) (by norm_num) hx10
  have hc10 : (-1992913869/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1962479333/2500000000) := cos_encl2 _ (2543/1024) (isub (-1992913869/2500000000) (-1962479333/2500000000) (imul_py (-1582196199/2000000000) (-7910591813/10000000000) pt49.1 hd10.1 (by norm_num)) (imul_px (-60674481/10000000000) (60674481/10000000000) pt49.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019060859/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097681659/5000000000) := sin_encl2 _ (2543/1024) (iadd (3019060859/5000000000) (3097681659/5000000000) (imul_nn (6116592057/10000000000) (6116892979/10000000000) pt49.2 hd10.1 (by norm_num)) (imul_nx (-78470339/10000000000) (78470339/10000000000) pt49.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2345841697/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-9075329/40000000) := imul_px (-2345841697/10000000000) (-9075329/40000000) hp10 hc10 (by norm_num)
  have hi10 : (1745175739/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1823127159/10000000000) := imul_nn (1745175739/10000000000) (1823127159/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (679663907/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7437678511/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31587894227/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (805256919/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11 : (1350253/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1350253/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (331/128) (5523/524288) (by norm_num) hx11
  have hc11 : (-4275559327/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2109877637/2500000000) := cos_encl2 _ (331/128) (isub (-4275559327/5000000000) (-2109877637/2500000000) (imul_py (-2123887573/2500000000) (-849507891/1000000000) pt50.1 hd11.1 (by norm_num)) (imul_px (-27784181/5000000000) (27784181/5000000000) pt50.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (207408511/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1072898917/2000000000) := sin_encl2 _ (331/128) (iadd (207408511/400000000) (1072898917/2000000000) (imul_nn (659338417/1250000000) (659375003/1250000000) pt50.2 hd11.1 (by norm_num)) (imul_nx (-89494561/10000000000) (89494561/10000000000) pt50.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2392121837/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2317081377/10000000000) := imul_px (-2392121837/10000000000) (-2317081377/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1423608619/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1500683731/10000000000) := imul_nn (1423608619/10000000000) (1500683731/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4404517233/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2560298567/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16505751423/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33710960491/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2400279907/10000000000) (-1015103581/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (17730787661/5000000000) (36502649407/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-26313340207/10000000000) (-25487895147/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (843494401/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4492273549/5000000000) := iadd (843494401/1250000000) (4492273549/5000000000) (iadd (6612259083/2000000000) (6894488449/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1182853749/2500000000) (1108929317/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-15802012731/10000000000) (-15216239593/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (15659694809/10000000000) (16507521041/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (860033387/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5686964507/10000000000) := isub (860033387/2500000000) (5686964507/10000000000) (isub (19947654589/10000000000) (5336664829/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (843494401/1250000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (860033387/2500000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (17/32) (69/128) (693/640) (4693321/16777216) (843494401/1250000000) (860033387/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (12199/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12199/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1531/2048) (49/16384) (by norm_num) hx2
  have hc2 : (9141429/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3676920439/5000000000) := cos_encl2 _ (1531/2048) (isub (9141429/12500000) (3676920439/5000000000) (imul_nn (183336891/250000000) (3666754219/5000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-508311/250000000) (508311/250000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (677654091/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (852554537/1250000000) := sin_encl2 _ (1531/2048) (iadd (677654091/1000000000) (852554537/1250000000) (imul_nn (33992367/50000000) (3399251903/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-2193249/1000000000) (2193249/1000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5005854213/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5061046521/10000000000) := imul_nn (5005854213/10000000000) (5061046521/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4638549381/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (293371739/625000000) := imul_nn (4638549381/10000000000) (293371739/625000000) hp2 hs2 (by norm_num)
  have hS2 : (15005854213/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15061046521/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4638549381/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (293371739/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (311943/262144) := imul_nn (309369/262144) (311943/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2427/2048) (1287/262144) (by norm_num) hx3
  have hc3 : (1858447301/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807915341/10000000000) := cos_encl2 _ (2427/2048) (isub (1858447301/5000000000) (3807915341/10000000000) (imul_nn (3762382299/10000000000) (940606911/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-45487697/10000000000) (45487697/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623313911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9283682879/10000000000) := sin_encl2 _ (2427/2048) (iadd (4623313911/5000000000) (9283682879/10000000000) (imul_nn (9265099519/10000000000) (4632605591/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-18471697/10000000000) (18471697/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2038235943/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2106149539/10000000000) := imul_nn (2038235943/10000000000) (2106149539/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1014115879/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5134784433/10000000000) := imul_nn (1014115879/2000000000) (5134784433/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4261022539/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (858359803/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1213641097/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9828732257/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1561473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1561473/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1531/1024) (6271/1048576) (by norm_num) hx4
  have hc4 : (348210971/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (407851469/5000000000) := cos_encl2 _ (1531/1024) (isub (348210971/5000000000) (407851469/5000000000) (imul_nn (756055679/10000000000) (756069201/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-59633737/10000000000) (59633737/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4983338509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975898671/10000000000) := sin_encl2 _ (1531/1024) (iadd (4983338509/5000000000) (9975898671/10000000000) (imul_nn (2492799671/2500000000) (1994275401/2000000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-2260833/5000000000) (2260833/5000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (326302749/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (77270583/2000000000) := imul_nn (326302749/10000000000) (77270583/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (933960841/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4725025921/10000000000) := imul_nn (933960841/2000000000) (4725025921/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3474078581/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (702141959/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14378932981/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7276879089/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913725/524288) := imul_nn (906435/524288) (913725/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3555/2048) (3645/524288) (by norm_num) hx5
  have hc5 : (-855765347/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314866947/2000000000) := cos_encl2 _ (3555/2048) (isub (-855765347/5000000000) (-314866947/2000000000) (imul_py (-205369071/1250000000) (-1642912861/10000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-34289063/5000000000) (34289063/5000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4926225701/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9875534343/10000000000) := sin_encl2 _ (3555/2048) (iadd (4926225701/5000000000) (9875534343/10000000000) (imul_nn (4931936839/5000000000) (9864112067/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-2855569/2500000000) (2855569/2500000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-718780589/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-65290153/1000000000) := imul_px (-718780589/10000000000) (-65290153/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2042983763/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2073682469/5000000000) := imul_nn (2042983763/5000000000) (2073682469/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4162903079/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3380129489/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18464900507/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4675280779/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034755/1048576) := imul_nn (2018237/1048576) (2034755/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1979/1024) (8259/1048576) (by norm_num) hx6
  have hc6 : (-1806721079/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466003763/10000000000) := cos_encl2 _ (1979/1024) (isub (-1806721079/5000000000) (-3466003763/10000000000) (imul_py (-3539777861/10000000000) (-176983403/500000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-73664297/10000000000) (73664297/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (582772969/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2345104749/2500000000) := sin_encl2 _ (1979/1024) (iadd (582772969/625000000) (2345104749/2500000000) (imul_nn (9352248197/10000000000) (9352538303/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-27880693/10000000000) (27880693/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-171932949/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1301000247/10000000000) := imul_px (-171932949/1250000000) (-1301000247/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3499997477/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (446334279/1250000000) := imul_nn (3499997477/10000000000) (446334279/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (3819037181/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7799823599/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (343201531/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5567949337/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (2191743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209409/1048576) := imul_nn (2191743/1048576) (2209409/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2149/1024) (8833/1048576) (by norm_num) hx7
  have hc7 : (-319339237/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4963702787/10000000000) := cos_encl2 _ (2149/1024) (isub (-319339237/625000000) (-4963702787/10000000000) (imul_py (-5036654641/10000000000) (-2518237969/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-72773151/10000000000) (72773151/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8596253477/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2170353897/2500000000) := sin_encl2 _ (2149/1024) (iadd (8596253477/10000000000) (2170353897/2500000000) (imul_nn (345547251/400000000) (863898779/1000000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-21213899/5000000000) (21213899/5000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1789829887/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-856273713/5000000000) := imul_px (-1789829887/10000000000) (-856273713/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (370728577/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1520547673/5000000000) := imul_nn (370728577/1250000000) (1520547673/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13486318837/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3471774943/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (124653633/50000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12656446347/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (1171105/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1171105/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4593/2048) (4703/524288) (by norm_num) hx8
  have hc8 : (-1258957299/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154124003/10000000000) := cos_encl2 _ (4593/2048) (isub (-1258957299/2000000000) (-6154124003/10000000000) (imul_py (-3112290233/5000000000) (-389020627/625000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-70206029/10000000000) (70206029/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7770380679/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (985295973/1250000000) := sin_encl2 _ (4593/2048) (iadd (7770380679/10000000000) (985295973/1250000000) (imul_nn (7826216789/10000000000) (3913265837/5000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-5583611/1000000000) (5583611/1000000000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2051914519/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1973734247/10000000000) := imul_px (-2051914519/10000000000) (-1973734247/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2492095781/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2569419139/10000000000) := imul_nn (2492095781/10000000000) (2569419139/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5717202159/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (476534621/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27422822381/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27882311833/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (1237359/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1237359/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4853/2048) (5009/524288) (by norm_num) hx9
  have hc9 : (-3616032609/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7098452813/10000000000) := cos_encl2 _ (4853/2048) (isub (-3616032609/5000000000) (-7098452813/10000000000) (imul_py (-3582711263/5000000000) (-1433019101/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-16660673/2500000000) (16660673/2500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6906660759/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (440243419/625000000) := sin_encl2 _ (4853/2048) (iadd (6906660759/10000000000) (440243419/625000000) (imul_nn (1743779639/2500000000) (6975436907/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-68457797/10000000000) (68457797/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2212413167/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2134578443/10000000000) := imul_px (-2212413167/10000000000) (-2134578443/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2076904581/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (215484857/1000000000) := imul_nn (2076904581/10000000000) (215484857/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (9221991151/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4889393541/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14749863481/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30037160403/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-4507409671/10000000000) (-208935737/500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15844579911/5000000000) (32524612749/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-19911718503/10000000000) (-19211205987/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (227188489/312500000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4567346011/5000000000) := iadd (227188489/312500000) (4567346011/5000000000) (iadd (27181750151/10000000000) (28345898009/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4953217903/5000000000) (1323574111/1250000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1730656703/1250000000) (-13367063779/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (18692141229/10000000000) (1939363713/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (775972491/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5741705283/10000000000) := isub (775972491/2000000000) (5741705283/10000000000) (isub (4654699917/2000000000) (1527115407/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (227188489/312500000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (775972491/2000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (69/128) (35/64) (693/640) (5132439/16777216) (227188489/312500000) (775972491/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390471/524288) := imul_nn (387257/524288) (390471/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1519/2048) (1607/524288) (by norm_num) hx2
  have hc2 : (229764893/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393923399/10000000000) := cos_encl2 _ (1519/2048) (isub (229764893/312500000) (7393923399/10000000000) (imul_nn (7373182669/10000000000) (3686608653/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20706093/10000000000) (20706093/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (168319653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6778017289/10000000000) := sin_encl2 _ (1519/2048) (iadd (168319653/250000000) (6778017289/10000000000) (imul_nn (6755385837/10000000000) (1688854393/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22599717/10000000000) (22599717/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (995712963/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1265287637/2500000000) := imul_nn (995712963/2000000000) (1265287637/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (569869413/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (927912397/2000000000) := imul_nn (569869413/1250000000) (927912397/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2995712963/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3765287637/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (569869413/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (927912397/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (1227291/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1227291/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2407/2048) (5093/1048576) (by norm_num) hx3
  have hc3 : (1903930409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (974387123/2500000000) := cos_encl2 _ (2407/2048) (isub (1903930409/5000000000) (974387123/2500000000) (imul_nn (963170483/2500000000) (1926363689/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22410557/5000000000) (22410557/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (230230143/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9246740453/10000000000) := sin_encl2 _ (2407/2048) (iadd (230230143/250000000) (9246740453/10000000000) (imul_nn (9227918661/10000000000) (1153503439/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18712941/10000000000) (18712941/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2052580781/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1068651199/5000000000) := imul_nn (2052580781/10000000000) (1068651199/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (248205483/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1014128783/2000000000) := imul_nn (248205483/500000000) (1014128783/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4257786399/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8599226473/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2380766241/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (97102059/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561883/1048576) := imul_nn (1549029/1048576) (1561883/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1519/1024) (6427/1048576) (by norm_num) hx4
  have hc4 : (40589579/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (186785079/2000000000) := cos_encl2 _ (1519/1024) (isub (40589579/500000000) (186785079/2000000000) (imul_nn (872850289/10000000000) (436433343/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61058709/10000000000) (61058709/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295193/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9967182381/10000000000) := sin_encl2 _ (1519/1024) (iadd (9956295193/10000000000) (9967182381/10000000000) (imul_nn (398465809/400000000) (9961832349/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-334377/625000000) (334377/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (372207961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43758331/1000000000) := imul_nn (372207961/10000000000) (43758331/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2282490009/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (116751099/250000000) := imul_nn (2282490009/5000000000) (116751099/250000000) hp4 hs4 (by norm_num)
  have hS4 : (17403353557/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (551126133/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7044022491/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (719012493/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813281/1048576) := imul_nn (1798367/1048576) (1813281/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3527/2048) (7457/1048576) (by norm_num) hx5
  have hc5 : (-315648923/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-35940047/250000000) := cos_encl2 _ (3527/2048) (isub (-315648923/2000000000) (-35940047/250000000) (imul_py (-753971157/5000000000) (-1507904181/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70302301/10000000000) (70302301/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1974935587/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (989637553/1000000000) := sin_encl2 _ (3527/2048) (iadd (1974935587/2000000000) (989637553/1000000000) (imul_nn (4942700871/5000000000) (9885651723/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-10723807/10000000000) (10723807/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-654523491/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-581390351/10000000000) := imul_px (-654523491/10000000000) (-581390351/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3993485647/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4104186507/10000000000) := imul_nn (3993485647/10000000000) (4104186507/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8374415033/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3410929181/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18081530629/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18484436367/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (1000993/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1009119/524288) := imul_nn (1000993/524288) (1009119/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1963/1024) (4063/524288) (by norm_num) hx6
  have hc6 : (-1733058047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1660109311/5000000000) := cos_encl2 _ (1963/1024) (isub (-1733058047/5000000000) (-1660109311/5000000000) (imul_py (-13254759/39062500) (-848279103/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7289779/1000000000) (7289779/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1172515629/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4716499689/5000000000) := sin_encl2 _ (1963/1024) (iadd (1172515629/1250000000) (4716499689/5000000000) (imul_nn (9406420973/10000000000) (9406703437/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-26295941/10000000000) (26295941/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-260208689/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1211871121/10000000000) := imul_px (-260208689/2000000000) (-1211871121/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (27389769/80000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3540776383/10000000000) := imul_nn (27389769/80000000) (3540776383/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15447786621/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (61885839/39062500) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10752625877/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (88100851/40000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (1087169/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1095999/524288) := imul_nn (1087169/524288) (1095999/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (533/256) (4415/524288) (by norm_num) hx7
  have hc7 : (-198639559/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4818930491/10000000000) := cos_encl2 _ (533/256) (isub (-198639559/400000000) (-4818930491/10000000000) (imul_py (-4892546469/10000000000) (-4892372997/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36721253/5000000000) (36721253/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (108498759/125000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8762609671/10000000000) := sin_encl2 _ (533/256) (iadd (108498759/125000000) (8762609671/10000000000) (imul_nn (8721100581/10000000000) (872140981/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-41199861/10000000000) (41199861/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-856668837/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1612808661/10000000000) := imul_px (-856668837/5000000000) (-1612808661/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2905005391/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (151161323/500000000) := imul_nn (2905005391/10000000000) (151161323/500000000) hp7 hs7 (by norm_num)
  have hS7 : (13734448947/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14229966123/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4882051429/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2504843921/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (2323061/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2342283/1048576) := imul_nn (2323061/1048576) (2342283/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1139/512) (9611/1048576) (by norm_num) hx8
  have hc8 : (-615493017/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6009164439/10000000000) := cos_encl2 _ (1139/512) (isub (-615493017/1000000000) (-6009164439/10000000000) (imul_py (-760271881/1250000000) (-6081919561/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36377561/5000000000) (36377561/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7881622909/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7993451901/10000000000) := sin_encl2 _ (1139/512) (iadd (7881622909/10000000000) (7993451901/10000000000) (imul_nn (793737069/1000000000) (198442603/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-55747781/10000000000) (55747781/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-986997317/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-932815583/5000000000) := imul_px (-986997317/5000000000) (-932815583/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2446962717/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (640910243/2500000000) := imul_nn (2446962717/10000000000) (640910243/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11760454313/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12364334957/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13428609931/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13806040091/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1227577/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1237703/524288) := imul_nn (1227577/524288) (1237703/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4815/2048) (5063/524288) (by norm_num) hx9
  have hc9 : (-710340287/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-217681503/312500000) := cos_encl2 _ (4815/2048) (isub (-710340287/1000000000) (-217681503/312500000) (imul_py (-1758692373/2500000000) (-3517220737/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34316689/5000000000) (34316689/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1407783049/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587557429/5000000000) := sin_encl2 _ (4815/2048) (iadd (1407783049/2000000000) (3587557429/5000000000) (imul_nn (3553424677/5000000000) (7107180749/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-67934109/10000000000) (67934109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1068034547/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-647679/3200000) := imul_px (-1068034547/5000000000) (-647679/3200000) hp9 hc9 (by norm_num)
  have hi9 : (204523901/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (431526731/2000000000) := imul_nn (204523901/1000000000) (431526731/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9624385219/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5170169041/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3612807359/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29769713837/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (80389/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (81051/32768) := imul_nn (80389/32768) (81051/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5045/2048) (331/32768) (by norm_num) hx10
  have hc10 : (-245322581/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1930793337/2500000000) := cos_encl2 _ (5045/2048) (isub (-245322581/312500000) (-1930793337/2500000000) (imul_py (-7786946609/10000000000) (-7786549331/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-63375983/10000000000) (63375983/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1548763071/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (635268923/1000000000) := sin_encl2 _ (5045/2048) (iadd (1548763071/2500000000) (635268923/1000000000) (imul_nn (6273710711/10000000000) (6274030803/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-78658427/10000000000) (78658427/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-222850041/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1057463839/5000000000) := imul_px (-222850041/1000000000) (-1057463839/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (848232129/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1803361631/10000000000) := imul_nn (848232129/5000000000) (1803361631/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (7395884809/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2056352601/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3059892313/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7893268867/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-372713909/1000000000) (-3235699603/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (1630348873/500000000) (33916389663/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-222850041/100000000) (-1057463839/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (659483427/1000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (59571333/62500000) := iadd (659483427/1000000000) (59571333/62500000) (iadd (2887983837/1000000000) (1534034503/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7881239749/10000000000) (8835890083/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-7153274911/5000000000) (-13387028869/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (848232129/500000000) (1803361631/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (808663077/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (247111893/400000000) := isub (808663077/2500000000) (247111893/400000000) (isub (10634134309/5000000000) (4628487981/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (659483427/1000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (808663077/2500000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (35/64) (9/16) (275/256) (4762611/16777216) (659483427/1000000000) (808663077/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (12199/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12199/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1531/2048) (49/16384) (by norm_num) hx2
  have hc2 : (9141429/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3676920439/5000000000) := cos_encl2 _ (1531/2048) (isub (9141429/12500000) (3676920439/5000000000) (imul_nn (183336891/250000000) (3666754219/5000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-508311/250000000) (508311/250000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (677654091/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (852554537/1250000000) := sin_encl2 _ (1531/2048) (iadd (677654091/1000000000) (852554537/1250000000) (imul_nn (33992367/50000000) (3399251903/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-2193249/1000000000) (2193249/1000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4951931101/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5033714009/10000000000) := imul_nn (4951931101/10000000000) (5033714009/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (28678643/62500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1167149463/2500000000) := imul_nn (28678643/62500000) (1167149463/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14951931101/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15033714009/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (28678643/62500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1167149463/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (311943/262144) := imul_nn (309369/262144) (311943/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2427/2048) (1287/262144) (by norm_num) hx3
  have hc3 : (1858447301/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807915341/10000000000) := cos_encl2 _ (2427/2048) (isub (1858447301/5000000000) (3807915341/10000000000) (imul_nn (3762382299/10000000000) (940606911/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-45487697/10000000000) (45487697/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623313911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9283682879/10000000000) := sin_encl2 _ (2427/2048) (iadd (4623313911/5000000000) (9283682879/10000000000) (imul_nn (9265099519/10000000000) (4632605591/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-18471697/10000000000) (18471697/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (400709311/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1044075091/5000000000) := imul_nn (400709311/2000000000) (1044075091/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2492140793/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5090902069/10000000000) := imul_nn (2492140793/5000000000) (5090902069/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2119434707/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17121864191/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4786432233/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9759499921/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1561473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1561473/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1531/1024) (6271/1048576) (by norm_num) hx4
  have hc4 : (348210971/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (407851469/5000000000) := cos_encl2 _ (1531/1024) (isub (348210971/5000000000) (407851469/5000000000) (imul_nn (756055679/10000000000) (756069201/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-59633737/10000000000) (59633737/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4983338509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975898671/10000000000) := sin_encl2 _ (1531/1024) (iadd (4983338509/5000000000) (9975898671/10000000000) (imul_nn (2492799671/2500000000) (1994275401/2000000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-2260833/5000000000) (2260833/5000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (159655383/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (382191119/10000000000) := imul_nn (159655383/5000000000) (382191119/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (571217513/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4674127909/10000000000) := imul_nn (571217513/1250000000) (4674127909/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8637394211/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1750405531/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1414260457/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1443362783/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913725/524288) := imul_nn (906435/524288) (913725/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3555/2048) (3645/524288) (by norm_num) hx5
  have hc5 : (-855765347/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314866947/2000000000) := cos_encl2 _ (3555/2048) (isub (-855765347/5000000000) (-314866947/2000000000) (imul_py (-205369071/1250000000) (-1642912861/10000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-34289063/5000000000) (34289063/5000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4926225701/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9875534343/10000000000) := sin_encl2 _ (3555/2048) (iadd (4926225701/5000000000) (9875534343/10000000000) (imul_nn (4931936839/5000000000) (9864112067/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-2855569/2500000000) (2855569/2500000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-709799377/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-318343707/5000000000) := imul_px (-709799377/10000000000) (-318343707/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3984496863/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4095543331/10000000000) := imul_nn (3984496863/10000000000) (4095543331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3312997809/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2108420987/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18127101433/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18529171161/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034755/1048576) := imul_nn (2018237/1048576) (2034755/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1979/1024) (8259/1048576) (by norm_num) hx6
  have hc6 : (-1806721079/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466003763/10000000000) := cos_encl2 _ (1979/1024) (isub (-1806721079/5000000000) (-3466003763/10000000000) (imul_py (-3539777861/10000000000) (-176983403/500000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-73664297/10000000000) (73664297/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (582772969/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2345104749/2500000000) := sin_encl2 _ (1979/1024) (iadd (582772969/625000000) (2345104749/2500000000) (imul_nn (9352248197/10000000000) (9352538303/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-27880693/10000000000) (27880693/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-678171923/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-316270579/2500000000) := imul_px (-678171923/5000000000) (-316270579/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3403369773/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3521039779/10000000000) := imul_nn (3403369773/10000000000) (3521039779/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15208645199/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (780114279/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10765235603/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1102510547/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (2191743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209409/1048576) := imul_nn (2191743/1048576) (2209409/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2149/1024) (8833/1048576) (by norm_num) hx7
  have hc7 : (-319339237/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4963702787/10000000000) := cos_encl2 _ (2149/1024) (isub (-319339237/625000000) (-4963702787/10000000000) (imul_py (-5036654641/10000000000) (-2518237969/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-72773151/10000000000) (72773151/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8596253477/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2170353897/2500000000) := sin_encl2 _ (2149/1024) (iadd (8596253477/10000000000) (2170353897/2500000000) (imul_nn (345547251/400000000) (863898779/1000000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-21213899/5000000000) (21213899/5000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-176282613/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1661261323/10000000000) := imul_px (-176282613/1000000000) (-1661261323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (11238321/39062500) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2995213333/10000000000) := imul_nn (11238321/39062500) (2995213333/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13445819069/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13941024257/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12203740691/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25045424273/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1171105/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1171105/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4593/2048) (4703/524288) (by norm_num) hx8
  have hc8 : (-1258957299/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154124003/10000000000) := cos_encl2 _ (4593/2048) (isub (-1258957299/2000000000) (-6154124003/10000000000) (imul_py (-3112290233/5000000000) (-389020627/625000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-70206029/10000000000) (70206029/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7770380679/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (985295973/1250000000) := sin_encl2 _ (4593/2048) (iadd (7770380679/10000000000) (985295973/1250000000) (imul_nn (7826216789/10000000000) (3913265837/5000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-5583611/1000000000) (5583611/1000000000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-7886129/39062500) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1910635939/10000000000) := imul_px (-7886129/39062500) (-1910635939/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2412425973/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2528014337/10000000000) := imul_nn (2412425973/10000000000) (2528014337/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2285394009/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6015194159/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5363981471/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2757343861/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1237359/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1237359/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4853/2048) (5009/524288) (by norm_num) hx9
  have hc9 : (-3616032609/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7098452813/10000000000) := cos_encl2 _ (4853/2048) (isub (-3616032609/5000000000) (-7098452813/10000000000) (imul_py (-3582711263/5000000000) (-1433019101/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-16660673/2500000000) (16660673/2500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6906660759/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (440243419/625000000) := sin_encl2 _ (4853/2048) (iadd (6906660759/10000000000) (440243419/625000000) (imul_nn (1743779639/2500000000) (6975436907/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-68457797/10000000000) (68457797/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-543689809/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1031269173/5000000000) := imul_px (-543689809/2500000000) (-1031269173/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (80272437/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2118174353/10000000000) := imul_nn (80272437/400000000) (2118174353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9252210809/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2491962493/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (720667957/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29691612963/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614433/1048576) := imul_nn (2593631/1048576) (2614433/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2543/1024) (10401/1048576) (by norm_num) hx10
  have hc10 : (-1992913869/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1962479333/2500000000) := cos_encl2 _ (2543/1024) (isub (-1992913869/2500000000) (-1962479333/2500000000) (imul_py (-1582196199/2000000000) (-7910591813/10000000000) pt49.1 hd10.1 (by norm_num)) (imul_px (-60674481/10000000000) (60674481/10000000000) pt49.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019060859/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097681659/5000000000) := sin_encl2 _ (2543/1024) (iadd (3019060859/5000000000) (3097681659/5000000000) (imul_nn (6116592057/10000000000) (6116892979/10000000000) pt49.2 hd10.1 (by norm_num)) (imul_nx (-78470339/10000000000) (78470339/10000000000) pt49.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2262943629/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1074817739/5000000000) := imul_px (-2262943629/10000000000) (-1074817739/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1653490109/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1758700937/10000000000) := imul_nn (1653490109/10000000000) (1758700937/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (349463359/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3909107247/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30480208389/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (314503139/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (1350253/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1350253/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (331/128) (5523/524288) (by norm_num) hx11
  have hc11 : (-4275559327/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2109877637/2500000000) := cos_encl2 _ (331/128) (isub (-4275559327/5000000000) (-2109877637/2500000000) (imul_py (-2123887573/2500000000) (-849507891/1000000000) pt50.1 hd11.1 (by norm_num)) (imul_px (-27784181/5000000000) (27784181/5000000000) pt50.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (207408511/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1072898917/2000000000) := sin_encl2 _ (331/128) (iadd (207408511/400000000) (1072898917/2000000000) (imul_nn (659338417/1250000000) (659375003/1250000000) pt50.2 hd11.1 (by norm_num)) (imul_nx (-89494561/10000000000) (89494561/10000000000) pt50.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-576038511/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-438090323/2000000000) := imul_px (-576038511/2500000000) (-438090323/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1345807631/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1445497647/10000000000) := imul_nn (1345807631/10000000000) (1445497647/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (292819571/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5627762879/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1591300801/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32895811547/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp76 rp77 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410869/524288) := imul_nn (1399499/524288) (1410869/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5489/2048) (5685/524288) (by norm_num) hx12
  have hc12 : (-4501250973/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905423261/10000000000) := cos_encl2 _ (5489/2048) (isub (-4501250973/5000000000) (-8905423261/10000000000) (imul_py (-4477112903/5000000000) (-8953699401/10000000000) pt75.1 hd12.1 (by norm_num)) (imul_px (-2413807/500000000) (2413807/500000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2177408821/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549265681/10000000000) := sin_encl2 _ (5489/2048) (iadd (2177408821/5000000000) (4549265681/10000000000) (imul_nn (4451910793/10000000000) (445217253/1000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-97093151/10000000000) (97093151/10000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-289132029/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2200973801/10000000000) := imul_px (-289132029/1250000000) (-2200973801/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (538146209/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1168864767/10000000000) := imul_nn (538146209/5000000000) (1168864767/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (296507113/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1713394539/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16451154219/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17032338157/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13 : (2888687/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912273/1048576) := imul_nn (2888687/1048576) (2912273/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5665/2048) (11793/1048576) (by norm_num) hx13
  have hc13 : (-9344563007/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1852297459/2000000000) := cos_encl2 _ (5665/2048) (isub (-9344563007/10000000000) (-1852297459/2000000000) (imul_py (-9303319341/10000000000) (-9302730961/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_px (-20621833/5000000000) (20621833/5000000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3562322071/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1885908467/5000000000) := sin_encl2 _ (5665/2048) (iadd (3562322071/10000000000) (1885908467/5000000000) (imul_nn (1833476769/5000000000) (3667185467/10000000000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-104631467/10000000000) (104631467/10000000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-287264193/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2188201763/10000000000) := imul_px (-287264193/1250000000) (-2188201763/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (841666051/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (927605023/10000000000) := imul_nn (841666051/10000000000) (927605023/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (231073/31250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (247717463/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33743974489/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34992281337/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-280617439/5000000000) (-1617511/500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (7249682019/2000000000) (9472519909/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-3734434509/1250000000) (-28446622919/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1162339829/2000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (9411106497/10000000000) := iadd (1162339829/2000000000) (9411106497/10000000000) (iadd (35687175217/10000000000) (4732216177/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (79431343/10000000000) (335289457/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-15855877481/10000000000) (-7381494419/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (10941658663/10000000000) (12058865299/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1391777441/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (3127688323/5000000000) := isub (1391777441/5000000000) (3127688323/5000000000) (isub (14842420181/10000000000) (17197035309/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1162339829/2000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1391777441/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (35/64) (9/16) (693/640) (2063015/8388608) (1162339829/2000000000) (1391777441/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (341/320) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (275/256) with g2 | g2
    · 
      rcases le_total σ (69/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (69/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (275/256) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (341/320) ≤ |s.im| → |s.im| ≤ (693/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c41
end EM

#print axioms EM.RB_T110_c41.zeta_ne_zero_rect
