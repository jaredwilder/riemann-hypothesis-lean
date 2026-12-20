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

namespace RB_T110_c43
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

theorem pt0 : ((3756709567/5000000000) ≤ Real.cos (369/512) ∧ Real.cos (369/512) ≤ (1502683827/2000000000)) ∧ ((6599131223/10000000000) ≤ Real.sin (369/512) ∧ Real.sin (369/512) ≤ (824891403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((103812637/250000000) ≤ Real.cos (585/512) ∧ Real.cos (585/512) ≤ (4152505481/10000000000)) ∧ ((454853543/500000000) ≤ Real.sin (585/512) ∧ Real.sin (585/512) ≤ (9097070861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1290293419/10000000000) ≤ Real.cos (369/256) ∧ Real.cos (369/256) ≤ (64514671/500000000)) ∧ ((9916407761/10000000000) ≤ Real.sin (369/256) ∧ Real.sin (369/256) ≤ (4958203881/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-102363901/1000000000) ≤ Real.cos (3427/2048) ∧ Real.cos (3427/2048) ≤ (-1023639009/10000000000)) ∧ ((9947470189/10000000000) ≤ Real.sin (3427/2048) ∧ Real.sin (3427/2048) ≤ (994747019/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-437342251/1000000000) ≤ Real.cos (259/128) ∧ Real.cos (259/128) ≤ (-4373422509/10000000000)) ∧ ((8992951437/10000000000) ≤ Real.sin (259/128) ∧ Real.sin (259/128) ≤ (4496475719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((7455129509/10000000000) ≤ Real.cos (747/1024) ∧ Real.cos (747/1024) ≤ (745512951/1000000000)) ∧ ((6664911401/10000000000) ≤ Real.sin (747/1024) ∧ Real.sin (747/1024) ≤ (3332455701/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((4023277537/10000000000) ≤ Real.cos (2369/2048) ∧ Real.cos (2369/2048) ≤ (2011638769/5000000000)) ∧ ((915495701/1000000000) ≤ Real.sin (2369/2048) ∧ Real.sin (2369/2048) ≤ (9154957011/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((555469373/5000000000) ≤ Real.cos (2989/2048) ∧ Real.cos (2989/2048) ≤ (1110938747/10000000000)) ∧ ((9938099169/10000000000) ≤ Real.sin (2989/2048) ∧ Real.sin (2989/2048) ≤ (993809917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((-1232256061/10000000000) ≤ Real.cos (1735/1024) ∧ Real.cos (1735/1024) ≤ (-61612803/500000000)) ∧ ((9923786827/10000000000) ≤ Real.sin (1735/1024) ∧ Real.sin (1735/1024) ≤ (2480946707/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-3102292227/10000000000) ≤ Real.cos (3863/2048) ∧ Real.cos (3863/2048) ≤ (-1551146113/5000000000)) ∧ ((9506617849/10000000000) ≤ Real.sin (3863/2048) ∧ Real.sin (3863/2048) ≤ (190132357/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((3706336517/5000000000) ≤ Real.cos (1507/2048) ∧ Real.cos (1507/2048) ≤ (1482534607/2000000000)) ∧ ((6712099409/10000000000) ≤ Real.sin (1507/2048) ∧ Real.sin (1507/2048) ≤ (671209941/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((3938171933/10000000000) ≤ Real.cos (597/512) ∧ Real.cos (597/512) ≤ (1969085967/5000000000)) ∧ ((4595943913/5000000000) ≤ Real.sin (597/512) ∧ Real.sin (597/512) ≤ (9191887827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((994403031/10000000000) ≤ Real.cos (3013/2048) ∧ Real.cos (3013/2048) ≤ (124300379/1250000000)) ∧ ((9950435297/10000000000) ≤ Real.sin (3013/2048) ∧ Real.sin (3013/2048) ≤ (4975217649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-1367813443/10000000000) ≤ Real.cos (1749/1024) ∧ Real.cos (1749/1024) ≤ (-683906721/5000000000)) ∧ ((4953006319/5000000000) ≤ Real.sin (1749/1024) ∧ Real.sin (1749/1024) ≤ (9906012639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-812612099/2500000000) ≤ Real.cos (3895/2048) ∧ Real.cos (3895/2048) ≤ (-650089679/2000000000)) ∧ ((9456986053/10000000000) ≤ Real.sin (3895/2048) ∧ Real.sin (3895/2048) ≤ (4728493027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((3983007073/10000000000) ≤ Real.cos (1189/1024) ∧ Real.cos (1189/1024) ≤ (1991503537/5000000000)) ∧ ((2293137243/2500000000) ≤ Real.sin (1189/1024) ∧ Real.sin (1189/1024) ≤ (9172548973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((1052688959/10000000000) ≤ Real.cos (3001/2048) ∧ Real.cos (3001/2048) ≤ (3289653/31250000)) ∧ ((497221897/500000000) ≤ Real.sin (3001/2048) ∧ Real.sin (3001/2048) ≤ (9944437941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-162508141/1250000000) ≤ Real.cos (871/512) ∧ Real.cos (871/512) ≤ (-1300065127/10000000000)) ∧ ((9915131399/10000000000) ≤ Real.sin (871/512) ∧ Real.sin (871/512) ≤ (49575657/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (749401/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (749401/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (369/512) (6311/1048576) (by norm_num) hx2
  have hc2 : (467097829/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7553136921/10000000000) := cos_encl2 _ (369/512) (isub (467097829/625000000) (7553136921/10000000000) (imul_nn (150265661/200000000) (1502683827/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19858893/5000000000) (19858893/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (819223893/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644351779/10000000000) := sin_encl2 _ (369/512) (iadd (819223893/1250000000) (6644351779/10000000000) (imul_nn (6599011699/10000000000) (824891403/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9044111/2000000000) (9044111/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5006045129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (204577589/400000000) := imul_nn (5006045129/10000000000) (204577589/400000000) hp2 hc2 (by norm_num)
  have hi2 : (4389949519/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (281192247/625000000) := imul_nn (4389949519/10000000000) (281192247/625000000) hp2 hs2 (by norm_num)
  have hS2 : (15006045129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (604577589/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4389949519/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (281192247/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1208183/1048576) := imul_nn (1187977/1048576) (1208183/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (585/512) (10103/1048576) (by norm_num) hx3
  have hc3 : (812932543/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240155501/10000000000) := cos_encl2 _ (585/512) (isub (812932543/2000000000) (4240155501/10000000000) (imul_nn (830462547/2000000000) (4152505481/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4382501/500000000) (4382501/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4528319667/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4568540067/5000000000) := sin_encl2 _ (585/512) (iadd (4528319667/5000000000) (4568540067/5000000000) (imul_nn (9096648607/10000000000) (9097070861/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40009273/10000000000) (40009273/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (538429261/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (457121041/2000000000) := imul_nn (538429261/2500000000) (457121041/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (599848003/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4925233969/10000000000) := imul_nn (599848003/1250000000) (4925233969/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17159762173/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1740004493/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9188733543/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9424309921/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (749401/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (749401/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (369/256) (6311/524288) (by norm_num) hx4
  have hc4 : (1170833389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (140965997/1000000000) := cos_encl2 _ (369/256) (isub (1170833389/10000000000) (140965997/1000000000) (imul_nn (1290199939/10000000000) (64514671/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2387331/200000000) (2387331/200000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2475039429/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965969691/5000000000) := sin_encl2 _ (369/256) (iadd (2475039429/2500000000) (4965969691/5000000000) (imul_nn (1239461167/1250000000) (4958203881/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-776581/500000000) (776581/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (131331539/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (646332161/10000000000) := imul_nn (131331539/2500000000) (646332161/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4441974277/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4553815793/10000000000) := imul_nn (4441974277/10000000000) (4553815793/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17685088329/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18046377091/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (681535391/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6989062857/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (869943/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884681/524288) := imul_nn (869943/524288) (884681/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3427/2048) (7369/524288) (by norm_num) hx5
  have hc5 : (-290863303/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-883723697/10000000000) := cos_encl2 _ (3427/2048) (isub (-290863303/2500000000) (-883723697/10000000000) (imul_py (-102363901/1000000000) (-1023537899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-69907101/5000000000) (69907101/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4966050061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1992371539/2000000000) := sin_encl2 _ (3427/2048) (iadd (4966050061/5000000000) (1992371539/2000000000) (imul_nn (9946487627/10000000000) (994747019/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2877501/2000000000) (2877501/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-117630093/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-87129323/2500000000) := imul_px (-117630093/2500000000) (-87129323/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1958479019/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (503593197/1250000000) := imul_nn (1958479019/5000000000) (503593197/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (17214567957/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17697859799/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8773832929/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1800687129/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (492519/262144) := imul_nn (484377/262144) (492519/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (477/256) (4071/262144) (by norm_num) hx6
  have hc6 : (-189501623/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2734276391/10000000000) := cos_encl2 _ (477/256) (isub (-189501623/625000000) (-2734276391/10000000000) (imul_py (-2883325023/10000000000) (-360372167/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-29740189/2000000000) (29740189/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9529371869/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (601255029/625000000) := sin_encl2 _ (477/256) (iadd (9529371869/10000000000) (601255029/625000000) (imul_nn (598384303/625000000) (1915060697/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-44776979/10000000000) (44776979/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-55334123/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-970450761/10000000000) := imul_px (-55334123/500000000) (-970450761/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (338216949/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3511307099/10000000000) := imul_nn (338216949/1000000000) (3511307099/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16107885497/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8363704519/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5232458837/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21518178389/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2104187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2139269/1048576) := imul_nn (2104187/1048576) (2139269/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (259/128) (17541/1048576) (by norm_num) hx7
  have hc7 : (-452386021/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4222372881/10000000000) := cos_encl2 _ (259/128) (isub (-452386021/1000000000) (-4222372881/10000000000) (imul_py (-437342251/1000000000) (-4372810581/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1504377/100000000) (1504377/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4459266389/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1813222361/2000000000) := sin_encl2 _ (259/128) (iadd (4459266389/5000000000) (1813222361/2000000000) (imul_nn (1798338629/2000000000) (4496475719/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-73160367/10000000000) (73160367/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1514055337/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-685415783/5000000000) := imul_px (-1514055337/10000000000) (-685415783/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1447741187/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1517132971/5000000000) := imul_nn (1447741187/5000000000) (1517132971/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (182422877/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (239946523/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11912658861/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24552444331/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1679625661/2500000000) (-3078386049/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (245698589/100000000) (12870851677/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-10598387359/10000000000) (-4797910481/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7252968897/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4994555147/5000000000) := iadd (7252968897/10000000000) (4994555147/5000000000) (iadd (557854883/312500000) (2448116407/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1881235919/1250000000) (8050205847/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2148338879/2000000000) (-10051305913/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (10134188309/5000000000) (10619930797/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3861331671/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6573729471/10000000000) := isub (3861331671/10000000000) (6573729471/10000000000) (isub (5020238653/2000000000) (26842106089/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7252968897/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3861331671/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (37/64) (671/640) (5615035/16777216) (7252968897/10000000000) (3861331671/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (33/32) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (749401/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (749401/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (369/512) (6311/1048576) (by norm_num) hx2
  have hc2 : (467097829/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7553136921/10000000000) := cos_encl2 _ (369/512) (isub (467097829/625000000) (7553136921/10000000000) (imul_nn (150265661/200000000) (1502683827/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19858893/5000000000) (19858893/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (819223893/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644351779/10000000000) := sin_encl2 _ (369/512) (iadd (819223893/1250000000) (6644351779/10000000000) (imul_nn (6599011699/10000000000) (824891403/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9044111/2000000000) (9044111/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (990424013/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5059347151/10000000000) := imul_nn (990424013/2000000000) (5059347151/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (434266103/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (556326507/1250000000) := imul_nn (434266103/1000000000) (556326507/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2990424013/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15059347151/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (434266103/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (556326507/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1208183/1048576) := imul_nn (1187977/1048576) (1208183/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (585/512) (10103/1048576) (by norm_num) hx3
  have hc3 : (812932543/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240155501/10000000000) := cos_encl2 _ (585/512) (isub (812932543/2000000000) (4240155501/10000000000) (imul_nn (830462547/2000000000) (4152505481/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4382501/500000000) (4382501/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4528319667/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4568540067/5000000000) := sin_encl2 _ (585/512) (iadd (4528319667/5000000000) (4568540067/5000000000) (imul_nn (9096648607/10000000000) (9097070861/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40009273/10000000000) (40009273/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (132316399/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1123352779/5000000000) := imul_nn (132316399/625000000) (1123352779/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (943422459/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (968281881/2000000000) := imul_nn (943422459/2000000000) (968281881/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17069182449/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17306052709/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (362390933/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9292021461/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (749401/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (749401/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (369/256) (6311/524288) (by norm_num) hx4
  have hc4 : (1170833389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (140965997/1000000000) := cos_encl2 _ (369/256) (isub (1170833389/10000000000) (140965997/1000000000) (imul_nn (1290199939/10000000000) (64514671/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2387331/200000000) (2387331/200000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2475039429/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965969691/5000000000) := sin_encl2 _ (369/256) (iadd (2475039429/2500000000) (4965969691/5000000000) (imul_nn (1239461167/1250000000) (4958203881/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-776581/500000000) (776581/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (102813899/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3162413/50000000) := imul_nn (102813899/2000000000) (3162413/50000000) hp4 hc4 (by norm_num)
  have hi4 : (4346791891/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (278514809/625000000) := imul_nn (4346791891/10000000000) (278514809/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2197906493/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17938535309/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (418955163/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2749651681/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (869943/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884681/524288) := imul_nn (869943/524288) (884681/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3427/2048) (7369/524288) (by norm_num) hx5
  have hc5 : (-290863303/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-883723697/10000000000) := cos_encl2 _ (3427/2048) (isub (-290863303/2500000000) (-883723697/10000000000) (imul_py (-102363901/1000000000) (-1023537899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-69907101/5000000000) (69907101/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4966050061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1992371539/2000000000) := sin_encl2 _ (3427/2048) (iadd (4966050061/5000000000) (1992371539/2000000000) (imul_nn (9946487627/10000000000) (994747019/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2877501/2000000000) (2877501/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-229417787/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-33986221/1000000000) := imul_px (-229417787/5000000000) (-33986221/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (763936853/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3928696609/10000000000) := imul_nn (763936853/2000000000) (3928696609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1712441637/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17598673099/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17226249481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8838477507/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3712220107/5000000000) (-139135883/200000000) hM hS5 (by norm_num)
  have e2 := imul_nn (17764569777/10000000000) (18533182523/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-229417787/1000000000) (-33986221/200000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (8045951693/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9877077323/10000000000) := iadd (8045951693/10000000000) (9877077323/10000000000) (iadd (10340129563/10000000000) (11576388373/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17659554381/10000000000) (4612777207/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7457465397/10000000000) (-6998163851/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (763936853/400000000) (3928696609/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (5014235187/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (68101529/100000000) := isub (5014235187/10000000000) (68101529/100000000) (isub (3082214779/1250000000) (1036342969/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8045951693/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5014235187/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (37/64) (19/32) (671/640) (413531/1048576) (8045951693/10000000000) (5014235187/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (671/640) ≤ t) (h4 : t ≤ (1353/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (671/640) ≤ t ∧ t ≤ (1353/1280) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (761587/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (768269/1048576) := imul_nn (761587/1048576) (768269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (747/1024) (3341/1048576) (by norm_num) hx2
  have hc2 : (929231969/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (467272839/625000000) := cos_encl2 _ (747/1024) (isub (929231969/1250000000) (467272839/625000000) (imul_nn (3727545833/5000000000) (745512951/1000000000) pt26.1 hd2.1 (by norm_num)) (imul_px (-10617957/5000000000) (10617957/5000000000) pt26.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3320561921/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6688665129/10000000000) := sin_encl2 _ (747/1024) (iadd (3320561921/5000000000) (6688665129/10000000000) (imul_nn (6664877569/10000000000) (3332455701/5000000000) pt26.2 hd2.1 (by norm_num)) (imul_px (-23753727/10000000000) (23753727/10000000000) pt26.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1244861591/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5062455603/10000000000) := imul_nn (1244861591/2500000000) (5062455603/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2224223947/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2264540879/5000000000) := imul_nn (2224223947/5000000000) (2264540879/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3744861591/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15062455603/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2224223947/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2264540879/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1207777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1218079/1048576) := imul_nn (1207777/1048576) (1218079/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2369/2048) (5151/1048576) (by norm_num) hx3
  have hc3 : (1989128199/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4068250133/10000000000) := cos_encl2 _ (2369/2048) (isub (1989128199/5000000000) (4068250133/10000000000) (imul_nn (4023228993/10000000000) (2011638769/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-8994519/2000000000) (8994519/2000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4567541347/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1834944173/2000000000) := sin_encl2 _ (2369/2048) (iadd (4567541347/5000000000) (1834944173/2000000000) (imul_nn (2288711637/2500000000) (9154957011/10000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-9881927/5000000000) (9881927/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2107933477/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (548235417/2500000000) := imul_nn (2107933477/10000000000) (548235417/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (484034831/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1236380939/2500000000) := imul_nn (484034831/1000000000) (1236380939/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17087379841/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17255397271/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2322199051/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4737302757/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1524045/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1536691/1048576) := imul_nn (1524045/1048576) (1536691/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2989/2048) (6323/1048576) (by norm_num) hx4
  have hc4 : (262747747/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1170866307/10000000000) := cos_encl2 _ (2989/2048) (isub (262747747/2500000000) (1170866307/10000000000) (imul_nn (277729637/2500000000) (1110938747/10000000000) pt28.1 hd4.1 (by norm_num)) (imul_px (-1498189/250000000) (1498189/250000000) pt28.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9931219431/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9944798223/10000000000) := sin_encl2 _ (2989/2048) (iadd (9931219431/10000000000) (9944798223/10000000000) (imul_nn (2484479621/2500000000) (993809917/1000000000) pt28.2 hd4.1 (by norm_num)) (imul_px (-6699053/10000000000) (6699053/10000000000) pt28.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (117888903/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (536844747/10000000000) := imul_nn (117888903/2500000000) (536844747/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2227955479/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (11399279/25000000) := imul_nn (2227955479/5000000000) (11399279/25000000) hp4 hs4 (by norm_num)
  have hS4 : (17558935453/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8896121009/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6872353581/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7017158557/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1769361/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1783919/1048576) := imul_nn (1769361/1048576) (1783919/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1735/1024) (7279/1048576) (by norm_num) hx5
  have hc5 : (-1301144959/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1163337471/10000000000) := cos_encl2 _ (1735/1024) (isub (-1301144959/10000000000) (-1163337471/10000000000) (imul_py (-1232256061/10000000000) (-1232226369/10000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-34444449/5000000000) (34444449/5000000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (198299873/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4966170449/5000000000) := sin_encl2 _ (1735/1024) (iadd (198299873/200000000) (4966170449/5000000000) (imul_nn (248088693/250000000) (2480946707/2500000000) pt29.2 hd5.1 (by norm_num)) (imul_nx (-855407/1000000000) (855407/1000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-131551317/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-458789581/10000000000) := imul_px (-131551317/2500000000) (-458789581/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3910211697/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4016808479/10000000000) := imul_nn (3910211697/10000000000) (4016808479/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3406546037/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17333452437/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17654918859/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18051125593/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1969765/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1985947/1048576) := imul_nn (1969765/1048576) (1985947/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3863/2048) (8091/1048576) (by norm_num) hx6
  have hc6 : (-198477937/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1514422553/5000000000) := cos_encl2 _ (3863/2048) (isub (-198477937/625000000) (-1514422553/5000000000) (imul_py (-3102292227/10000000000) (-3102199871/10000000000) pt30.1 hd6.1 (by norm_num)) (imul_px (-14670953/2000000000) (14670953/2000000000) pt30.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9482396997/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2382638923/2500000000) := sin_encl2 _ (3863/2048) (iadd (9482396997/10000000000) (2382638923/2500000000) (imul_nn (9506334839/10000000000) (190132357/200000000) pt30.2 hd6.1 (by norm_num)) (imul_nx (-11968921/5000000000) (11968921/5000000000) pt30.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1159103801/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1074999239/10000000000) := imul_px (-1159103801/10000000000) (-1074999239/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (420687143/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (869657691/2500000000) := imul_nn (420687143/1250000000) (869657691/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (992101649/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8129226599/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21020416003/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21529756357/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-284522931/400000000) (-669668613/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (22038592403/10000000000) (910305011/400000000) hT hI6 (by norm_num)
  have e3 := icmul (-3477311403/5000000000) (-3224997717/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3985448161/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9610943711/10000000000) := iadd (3985448161/5000000000) (9610943711/10000000000) (iadd (1865689891/1250000000) (3212187829/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16642505161/10000000000) (17185693107/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9419268407/10000000000) (-8867988001/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (1262061429/625000000) (2608973073/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2319354289/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (128239573/200000000) := isub (2319354289/5000000000) (128239573/200000000) (isub (12755246581/5000000000) (13302480757/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3985448161/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2319354289/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (1353/1280) (6123645/16777216) (3985448161/5000000000) (2319354289/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (1353/1280) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1353/1280) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192067/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (193725/262144) := imul_nn (192067/262144) (193725/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1507/2048) (829/262144) (by norm_num) hx2
  have hc2 : (7391409731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (929237409/1250000000) := cos_encl2 _ (1507/2048) (isub (7391409731/10000000000) (929237409/1250000000) (imul_nn (115822437/156250000) (1482534607/2000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-21226237/10000000000) (21226237/10000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6688624127/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6735541129/10000000000) := sin_encl2 _ (1507/2048) (iadd (6688624127/10000000000) (6735541129/10000000000) (imul_nn (3356032923/5000000000) (671209941/1000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-23441719/10000000000) (23441719/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4951014593/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5033700587/10000000000) := imul_nn (4951014593/10000000000) (5033700587/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4480265181/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (912164561/2000000000) := imul_nn (4480265181/10000000000) (912164561/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14951014593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15033700587/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4480265181/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (912164561/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1217677/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1227635/1048576) := imul_nn (1217677/1048576) (1227635/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (597/512) (4979/1048576) (by norm_num) hx3
  have hc3 : (1947240643/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (497727273/1250000000) := cos_encl2 _ (597/512) (isub (1947240643/5000000000) (497727273/1250000000) (imul_nn (246132971/625000000) (1969085967/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-34917/8000000) (34917/8000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1834616881/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1151323453/1250000000) := sin_encl2 _ (597/512) (iadd (1834616881/2000000000) (1151323453/1250000000) (imul_nn (4595892101/5000000000) (9191887827/10000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-18699797/10000000000) (18699797/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (206354409/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1073175779/5000000000) := imul_nn (206354409/1000000000) (1073175779/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (972096807/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (620607163/1250000000) := imul_nn (972096807/2000000000) (620607163/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (17014558683/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3436010429/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (291898413/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9525680109/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (768141/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (768141/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3013/2048) (3187/524288) (by norm_num) hx4
  have hc4 : (933898747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1054888943/10000000000) := cos_encl2 _ (3013/2048) (isub (933898747/10000000000) (1054888943/10000000000) (imul_nn (497192329/5000000000) (124300379/1250000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-60485911/10000000000) (60485911/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (248605169/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2489119999/2500000000) := sin_encl2 _ (3013/2048) (iadd (248605169/250000000) (2489119999/2500000000) (imul_nn (4975125729/5000000000) (4975217649/5000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-3022349/5000000000) (3022349/5000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (209509501/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (241834437/5000000000) := imul_nn (209509501/5000000000) (241834437/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (178469523/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2282533859/5000000000) := imul_nn (178469523/400000000) (2282533859/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3486715537/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17663721019/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13802487291/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14090747827/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (55737/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55737/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1749/1024) (231/32768) (by norm_num) hx5
  have hc5 : (-1437646479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-648973209/5000000000) := cos_encl2 _ (1749/1024) (isub (-1437646479/10000000000) (-648973209/5000000000) (imul_py (-1367813443/10000000000) (-683889727/5000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-17458259/2500000000) (17458259/2500000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896124007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9915655123/10000000000) := sin_encl2 _ (1749/1024) (iadd (9896124007/10000000000) (9915655123/10000000000) (imul_nn (9905766491/10000000000) (9906012639/10000000000) pt34.2 hd5.1 (by norm_num)) (imul_nx (-2410621/2500000000) (2410621/2500000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-581408817/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-102375159/2000000000) := imul_px (-581408817/10000000000) (-102375159/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (487846251/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2005030233/5000000000) := imul_nn (487846251/1250000000) (2005030233/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4213042217/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2143980653/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17705257299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18100808293/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (992973/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1001267/524288) := imul_nn (992973/524288) (1001267/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3895/2048) (4147/524288) (by norm_num) hx6
  have hc6 : (-1662625513/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3175544083/10000000000) := cos_encl2 _ (3895/2048) (isub (-1662625513/5000000000) (-3175544083/10000000000) (imul_py (-812612099/2500000000) (-3250346713/10000000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-7480263/1000000000) (7480263/1000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4715489951/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9482696369/10000000000) := sin_encl2 _ (3895/2048) (iadd (4715489951/5000000000) (9482696369/10000000000) (imul_nn (9456690217/10000000000) (4728493027/5000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-5142063/2000000000) (5142063/2000000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1213708927/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-563532857/5000000000) := imul_px (-1213708927/10000000000) (-563532857/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3347248163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1730581111/5000000000) := imul_nn (3347248163/10000000000) (1730581111/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15638459941/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1602477951/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10526252731/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4312394103/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1752710259/2500000000) (-6597475287/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (5563289041/2500000000) (22976974831/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3641126781/5000000000) (-1690598571/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3980030783/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (480855263/500000000) := iadd (3980030783/5000000000) (480855263/500000000) (iadd (1905289391/1250000000) (2047437443/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16530340859/10000000000) (8538202833/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9433362101/10000000000) (-8881525741/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (10041744489/5000000000) (5191743333/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1161223317/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6426278789/10000000000) := isub (1161223317/2500000000) (6426278789/10000000000) (isub (127059333/50000000) (26509767767/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3980030783/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1161223317/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (341/320) (6123645/16777216) (3980030783/5000000000) (1161223317/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (671/640) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (671/640) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (381011/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (387501/524288) := imul_nn (381011/524288) (387501/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1501/2048) (3245/524288) (by norm_num) hx2
  have hc2 : (230961071/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3736857233/5000000000) := cos_encl2 _ (1501/2048) (isub (230961071/312500000) (3736857233/5000000000) (imul_nn (7432163189/10000000000) (7432305549/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-41408917/10000000000) (41408917/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6644224559/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3368177467/5000000000) := sin_encl2 _ (1501/2048) (iadd (6644224559/10000000000) (3368177467/5000000000) (imul_nn (836278209/1250000000) (6690353821/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-46001113/10000000000) (46001113/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2448623999/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2503073649/5000000000) := imul_nn (2448623999/5000000000) (2503073649/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4402583853/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (564029861/1250000000) := imul_nn (4402583853/10000000000) (564029861/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7448623999/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7503073649/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4402583853/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (564029861/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (603747/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (613789/524288) := imul_nn (603747/524288) (613789/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1189/1024) (5021/524288) (by norm_num) hx3
  have hc3 : (1947490389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2035425359/5000000000) := cos_encl2 _ (1189/1024) (isub (1947490389/5000000000) (2035425359/5000000000) (imul_nn (1991412211/5000000000) (1991503537/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-21960911/2500000000) (21960911/2500000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (570873993/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4605346713/5000000000) := sin_encl2 _ (1189/1024) (iadd (570873993/625000000) (4605346713/5000000000) (imul_nn (9172128341/10000000000) (9172548973/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-38144453/10000000000) (38144453/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (405736853/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (33703079/156250000) := imul_nn (405736853/2000000000) (33703079/156250000) hp3 hc3 (by norm_num)
  have hi3 : (2378698439/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (976082887/2000000000) := imul_nn (2378698439/5000000000) (976082887/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16925932263/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8581572177/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9159980731/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9392653323/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (761997/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (761997/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3001/2048) (6259/524288) (by norm_num) hx4
  have hc4 : (933896299/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (585703303/5000000000) := cos_encl2 _ (3001/2048) (isub (933896299/10000000000) (585703303/5000000000) (imul_nn (210522789/2000000000) (3289653/31250000) pt38.1 hd4.1 (by norm_num)) (imul_px (-59358823/5000000000) (59358823/5000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9931162207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4978502521/5000000000) := sin_encl2 _ (3001/2048) (iadd (9931162207/10000000000) (4978502521/5000000000) (imul_nn (2485932327/2500000000) (9944437941/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-12567101/10000000000) (12567101/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (410039211/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (105116739/2000000000) := imul_nn (410039211/10000000000) (105116739/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4360404813/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (223374167/500000000) := imul_nn (4360404813/10000000000) (223374167/500000000) hp4 hs4 (by norm_num)
  have hS4 : (8667985737/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17688728049/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1690048193/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13860136663/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (55289/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55289/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (871/512) (455/32768) (by norm_num) hx5
  have hc5 : (-718870833/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-581131629/5000000000) := cos_encl2 _ (871/512) (isub (-718870833/5000000000) (-581131629/5000000000) (imul_py (-162508141/1250000000) (-324984949/2500000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-68838269/5000000000) (68838269/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896123493/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483295863/2500000000) := sin_encl2 _ (871/512) (iadd (9896123493/10000000000) (2483295863/2500000000) (imul_nn (1982835109/2000000000) (49575657/50000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-4513013/2500000000) (4513013/2500000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-28350389/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-111745719/2500000000) := imul_px (-28350389/500000000) (-111745719/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3805848383/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (979347059/2500000000) := imul_nn (3805848383/10000000000) (979347059/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (8384481847/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17241745173/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17326233927/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17777524899/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (246225/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (250287/131072) := imul_nn (246225/131072) (250287/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3879/2048) (2031/131072) (by norm_num) hx6
  have hc6 : (-1661697551/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3029158053/10000000000) := cos_encl2 _ (3879/2048) (isub (-1661697551/5000000000) (-3029158053/10000000000) (imul_py (-3176467249/10000000000) (-1588042953/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-146927853/10000000000) (146927853/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (471586633/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1906262327/2000000000) := sin_encl2 _ (3879/2048) (iadd (471586633/500000000) (1906262327/2000000000) (imul_nn (4740476487/5000000000) (9482091321/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-24610157/5000000000) (24610157/5000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-73721379/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1045428843/10000000000) := imul_px (-73721379/625000000) (-1045428843/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (651019537/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1691430397/5000000000) := imul_nn (651019537/2000000000) (1691430397/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1558942163/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1619631633/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5145332903/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21160385693/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-854102619/1250000000) (-6333202537/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (21578239861/10000000000) (4509807201/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-221164137/312500000) (-3136286529/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (306726661/400000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (994326041/1000000000) := iadd (306726661/400000000) (994326041/1000000000) (iadd (14745418909/10000000000) (4053958367/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (102153339/62500000) (1725919959/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1785407543/2000000000) (-8361165967/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (1953058611/1000000000) (5074291191/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4408535443/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1331130239/2000000000) := isub (4408535443/10000000000) (1331130239/2000000000) (isub (24705700207/10000000000) (5237247461/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (306726661/400000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4408535443/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (37/64) (19/32) (341/320) (5954583/16777216) (306726661/400000000) (4408535443/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (33/32) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (749401/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (749401/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (369/512) (6311/1048576) (by norm_num) hx2
  have hc2 : (467097829/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7553136921/10000000000) := cos_encl2 _ (369/512) (isub (467097829/625000000) (7553136921/10000000000) (imul_nn (150265661/200000000) (1502683827/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19858893/5000000000) (19858893/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (819223893/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644351779/10000000000) := sin_encl2 _ (369/512) (iadd (819223893/1250000000) (6644351779/10000000000) (imul_nn (6599011699/10000000000) (824891403/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9044111/2000000000) (9044111/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2423003169/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2502423971/5000000000) := imul_nn (2423003169/5000000000) (2502423971/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2124803377/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4402670133/10000000000) := imul_nn (2124803377/5000000000) (4402670133/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7423003169/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7502423971/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2124803377/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4402670133/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1208183/1048576) := imul_nn (1187977/1048576) (1208183/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (585/512) (10103/1048576) (by norm_num) hx3
  have hc3 : (812932543/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240155501/10000000000) := cos_encl2 _ (585/512) (isub (812932543/2000000000) (4240155501/10000000000) (imul_nn (830462547/2000000000) (4152505481/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4382501/500000000) (4382501/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4528319667/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4568540067/5000000000) := sin_encl2 _ (585/512) (iadd (4528319667/5000000000) (4568540067/5000000000) (imul_nn (9096648607/10000000000) (9097070861/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-40009273/10000000000) (40009273/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2045613477/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (88338733/400000000) := imul_nn (2045613477/10000000000) (88338733/400000000) hp3 hc3 (by norm_num)
  have hi3 : (284869631/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4759012269/10000000000) := imul_nn (284869631/625000000) (4759012269/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3378323963/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17213316267/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (176150417/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4580841201/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (749401/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (749401/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (369/256) (6311/524288) (by norm_num) hx4
  have hc4 : (1170833389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (140965997/1000000000) := cos_encl2 _ (369/256) (isub (1170833389/10000000000) (140965997/1000000000) (imul_nn (1290199939/10000000000) (64514671/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2387331/200000000) (2387331/200000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2475039429/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965969691/5000000000) := sin_encl2 _ (369/256) (iadd (2475039429/2500000000) (4965969691/5000000000) (imul_nn (1239461167/1250000000) (4958203881/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-776581/500000000) (776581/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (61534329/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (309464903/5000000000) := imul_nn (61534329/1250000000) (309464903/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (520312769/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2180374501/5000000000) := imul_nn (520312769/1250000000) (2180374501/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17383894447/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17832246073/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6485011501/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3380607851/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (869943/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884681/524288) := imul_nn (869943/524288) (884681/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3427/2048) (7369/524288) (by norm_num) hx5
  have hc5 : (-290863303/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-883723697/10000000000) := cos_encl2 _ (3427/2048) (isub (-290863303/2500000000) (-883723697/10000000000) (imul_py (-102363901/1000000000) (-1023537899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-69907101/5000000000) (69907101/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4966050061/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1992371539/2000000000) := sin_encl2 _ (3427/2048) (iadd (4966050061/5000000000) (1992371539/2000000000) (imul_nn (9946487627/10000000000) (994747019/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2877501/2000000000) (2877501/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-55930107/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-161595807/5000000000) := imul_px (-55930107/1250000000) (-161595807/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1816162387/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1915565697/5000000000) := imul_nn (1816162387/5000000000) (1915565697/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16936453591/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17509054459/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (64852921/39062500) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8676781399/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3556526687/5000000000) (-396948131/625000000) hM hS5 (by norm_num)
  have e2 := imul_nn (2140146393/1250000000) (18194125997/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-55930107/250000000) (-161595807/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (777091349/1000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10226997831/10000000000) := iadd (777091349/1000000000) (10226997831/10000000000) (iadd (1000811777/1000000000) (11842955901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3493143553/2000000000) (3671429857/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7049884887/10000000000) (-194558763/312500000) hM hI5 (by norm_num)
  have f3 := icmul (1816162387/1000000000) (1915565697/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4535941211/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3622705151/5000000000) := isub (4535941211/10000000000) (3622705151/5000000000) (isub (23691598181/10000000000) (6351758543/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (777091349/1000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4535941211/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (5/8) (671/640) (3226091/8388608) (777091349/1000000000) (4535941211/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (671/640) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (671/640) ≤ t ∧ t ≤ (341/320) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (381011/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (387501/524288) := imul_nn (381011/524288) (387501/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1501/2048) (3245/524288) (by norm_num) hx2
  have hc2 : (230961071/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3736857233/5000000000) := cos_encl2 _ (1501/2048) (isub (230961071/312500000) (3736857233/5000000000) (imul_nn (7432163189/10000000000) (7432305549/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-41408917/10000000000) (41408917/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6644224559/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3368177467/5000000000) := sin_encl2 _ (1501/2048) (iadd (6644224559/10000000000) (3368177467/5000000000) (imul_nn (836278209/1250000000) (6690353821/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-46001113/10000000000) (46001113/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2396155033/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2476110579/5000000000) := imul_nn (2396155033/5000000000) (2476110579/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2154122777/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4463633121/10000000000) := imul_nn (2154122777/5000000000) (4463633121/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7396155033/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7476110579/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2154122777/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4463633121/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (603747/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (613789/524288) := imul_nn (603747/524288) (613789/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1189/1024) (5021/524288) (by norm_num) hx3
  have hc3 : (1947490389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2035425359/5000000000) := cos_encl2 _ (1189/1024) (isub (1947490389/5000000000) (2035425359/5000000000) (imul_nn (1991412211/5000000000) (1991503537/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-21960911/2500000000) (21960911/2500000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (570873993/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4605346713/5000000000) := sin_encl2 _ (1189/1024) (iadd (570873993/625000000) (4605346713/5000000000) (imul_nn (9172128341/10000000000) (9172548973/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-38144453/10000000000) (38144453/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (980109019/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1060143297/5000000000) := imul_nn (980109019/5000000000) (1060143297/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (574604889/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4797353463/10000000000) := imul_nn (574604889/1250000000) (4797353463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2094066013/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2134063469/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4452542333/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1157623323/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (761997/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (774515/524288) := imul_nn (761997/524288) (774515/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3001/2048) (6259/524288) (by norm_num) hx4
  have hc4 : (933896299/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (585703303/5000000000) := cos_encl2 _ (3001/2048) (isub (933896299/10000000000) (585703303/5000000000) (imul_nn (210522789/2000000000) (3289653/31250000) pt38.1 hd4.1 (by norm_num)) (imul_px (-59358823/5000000000) (59358823/5000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9931162207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4978502521/5000000000) := sin_encl2 _ (3001/2048) (iadd (9931162207/10000000000) (4978502521/5000000000) (imul_nn (2485932327/2500000000) (9944437941/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-12567101/10000000000) (12567101/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (392654891/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (514321523/10000000000) := imul_nn (392654891/10000000000) (514321523/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4175537931/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4371754411/10000000000) := imul_nn (4175537931/10000000000) (4371754411/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3429036599/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (703473171/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13080622597/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2726548199/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (55289/32768) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56199/32768) := imul_nn (55289/32768) (56199/32768) hT hL5 (by norm_num)
  have hd5 := dtrig _ (871/512) (455/32768) (by norm_num) hx5
  have hc5 : (-718870833/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-581131629/5000000000) := cos_encl2 _ (871/512) (isub (-718870833/5000000000) (-581131629/5000000000) (imul_py (-162508141/1250000000) (-324984949/2500000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-68838269/5000000000) (68838269/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9896123493/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483295863/2500000000) := sin_encl2 _ (871/512) (iadd (9896123493/10000000000) (2483295863/2500000000) (imul_nn (1982835109/2000000000) (49575657/50000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-4513013/2500000000) (4513013/2500000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-276463357/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4250579/100000000) := imul_px (-276463357/5000000000) (-4250579/100000000) hp5 hc5 (by norm_num)
  have hi5 : (3619167557/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3820103853/10000000000) := imul_nn (3619167557/10000000000) (3820103853/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16592256281/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (137294171/80000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8349895077/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1090802803/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6 : (246225/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (250287/131072) := imul_nn (246225/131072) (250287/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3879/2048) (2031/131072) (by norm_num) hx6
  have hc6 : (-1661697551/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3029158053/10000000000) := cos_encl2 _ (3879/2048) (isub (-1661697551/5000000000) (-3029158053/10000000000) (imul_py (-3176467249/10000000000) (-1588042953/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-146927853/10000000000) (146927853/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (471586633/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1906262327/2000000000) := sin_encl2 _ (3879/2048) (iadd (471586633/500000000) (1906262327/2000000000) (imul_nn (4740476487/5000000000) (9482091321/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-24610157/5000000000) (24610157/5000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-114697749/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-988501193/10000000000) := imul_px (-114697749/1000000000) (-988501193/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (192365313/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1644733707/5000000000) := imul_nn (192365313/625000000) (1644733707/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15445278791/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8086635091/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9888817581/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10371156131/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1642597753/2500000000) (-2895989773/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4147122873/2000000000) (4420705301/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-344093247/500000000) (-2965503579/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7283358413/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (10380539801/10000000000) := iadd (7283358413/10000000000) (10380539801/10000000000) (iadd (14165223353/10000000000) (16311546959/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8096704741/5000000000) (8617320519/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-8426564357/10000000000) (-1483322637/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (577095939/312500000) (4934201121/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3873218183/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (7194135347/10000000000) := isub (3873218183/10000000000) (7194135347/10000000000) (isub (23610022667/10000000000) (5132241079/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7283358413/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3873218183/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (19/32) (5/8) (341/320) (2895095/8388608) (7283358413/10000000000) (3873218183/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (33/32) ≤ t) (h4 : t ≤ (341/320)) : ZC σ t := by
  rcases le_total σ (19/32) with g1 | g1
  · 
    rcases le_total t (671/640) with g2 | g2
    · 
      rcases le_total σ (37/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (37/64) with g4 | g4
      · 
        rcases le_total t (1353/1280) with g5 | g5
        · 
          exact bx2 σ t h1 g4 g2 g5
        · 
          exact bx3 σ t h1 g4 g5 h4
      · 
        exact bx4 σ t g4 g1 g2 h4
  · 
    rcases le_total t (671/640) with g6 | g6
    · 
      exact bx5 σ t g1 h2 h3 g6
    · 
      exact bx6 σ t g1 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (5/8) → (33/32) ≤ |s.im| → |s.im| ≤ (341/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c43
end EM

#print axioms EM.RB_T110_c43.zeta_ne_zero_rect
