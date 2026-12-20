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

namespace RB_T110_c9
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

theorem pt0 : ((8858739511/10000000000) ≤ Real.cos (247/512) ∧ Real.cos (247/512) ≤ (1107342439/1250000000)) ∧ ((4639260099/10000000000) ≤ Real.sin (247/512) ∧ Real.sin (247/512) ≤ (46392601/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1804064457/2500000000) ≤ Real.cos (783/1024) ∧ Real.cos (783/1024) ≤ (7216257829/10000000000)) ∧ ((6922833447/10000000000) ≤ Real.sin (783/1024) ∧ Real.sin (783/1024) ≤ (865354181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1139090629/2000000000) ≤ Real.cos (247/256) ∧ Real.cos (247/256) ≤ (2847726573/5000000000)) ∧ ((8219599349/10000000000) ≤ Real.sin (247/256) ∧ Real.sin (247/256) ≤ (164391987/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((3541563051/5000000000) ≤ Real.cos (1605/2048) ∧ Real.cos (1605/2048) ≤ (7083126103/10000000000)) ∧ ((7058988923/10000000000) ≤ Real.sin (1605/2048) ∧ Real.sin (1605/2048) ≤ (1764747231/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((5497181487/10000000000) ≤ Real.cos (2025/2048) ∧ Real.cos (2025/2048) ≤ (343573843/625000000)) ∧ ((8353502001/10000000000) ≤ Real.sin (2025/2048) ∧ Real.sin (2025/2048) ≤ (4176751001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((4103584597/10000000000) ≤ Real.cos (2351/2048) ∧ Real.cos (2351/2048) ≤ (2051792299/5000000000)) ∧ ((911924303/1000000000) ≤ Real.sin (2351/2048) ∧ Real.sin (2351/2048) ≤ (9119243031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((551962777/625000000) ≤ Real.cos (125/256) ∧ Real.cos (125/256) ≤ (8831404433/10000000000)) ∧ ((4691086841/10000000000) ≤ Real.sin (125/256) ∧ Real.sin (125/256) ≤ (2345543421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((1787077253/2500000000) ≤ Real.cos (793/1024) ∧ Real.cos (793/1024) ≤ (7148309013/10000000000)) ∧ ((6992973491/10000000000) ≤ Real.sin (793/1024) ∧ Real.sin (793/1024) ≤ (1748243373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5594694391/10000000000) ≤ Real.cos (2001/2048) ∧ Real.cos (2001/2048) ≤ (699336799/1250000000)) ∧ ((8288509797/10000000000) ≤ Real.sin (2001/2048) ∧ Real.sin (2001/2048) ≤ (4144254899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8745216737/10000000000) ≤ Real.cos (1037/2048) ∧ Real.cos (1037/2048) ≤ (4372608369/5000000000)) ∧ ((4849864349/10000000000) ≤ Real.sin (1037/2048) ∧ Real.sin (1037/2048) ≤ (96997287/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((3473712933/5000000000) ≤ Real.cos (411/512) ∧ Real.cos (411/512) ≤ (6947425867/10000000000)) ∧ ((7192584641/10000000000) ≤ Real.sin (411/512) ∧ Real.sin (411/512) ≤ (3596292321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((5295763157/10000000000) ≤ Real.cos (1037/1024) ∧ Real.cos (1037/1024) ≤ (2647881579/5000000000)) ∧ ((8482622977/10000000000) ≤ Real.sin (1037/1024) ∧ Real.sin (1037/1024) ≤ (4241311489/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((769644209/2000000000) ≤ Real.cos (301/256) ∧ Real.cos (301/256) ≤ (1924110523/5000000000)) ∧ ((73839261/80000000) ≤ Real.sin (301/256) ∧ Real.sin (301/256) ≤ (4614953813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((8687783211/10000000000) ≤ Real.cos (1061/2048) ∧ Real.cos (1061/2048) ≤ (2171945803/2500000000)) ∧ ((2476006001/5000000000) ≤ Real.sin (1061/2048) ∧ Real.sin (1061/2048) ≤ (4952012003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((170319537/250000000) ≤ Real.cos (841/1024) ∧ Real.cos (841/1024) ≤ (6812781481/10000000000)) ∧ ((7320246477/10000000000) ≤ Real.sin (841/1024) ∧ Real.sin (841/1024) ≤ (3660123239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((5091313449/10000000000) ≤ Real.cos (2123/2048) ∧ Real.cos (2123/2048) ≤ (101826269/200000000)) ∧ ((4303444183/5000000000) ≤ Real.sin (2123/2048) ∧ Real.sin (2123/2048) ≤ (8606888367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((3594433677/10000000000) ≤ Real.cos (77/64) ∧ Real.cos (77/64) ≤ (1797216839/5000000000)) ∧ ((9331669011/10000000000) ≤ Real.sin (77/64) ∧ Real.sin (77/64) ≤ (2332917253/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((1743329921/2000000000) ≤ Real.cos (1049/2048) ∧ Real.cos (1049/2048) ≤ (4358324803/5000000000)) ∧ ((4901022307/10000000000) ≤ Real.sin (1049/2048) ∧ Real.sin (1049/2048) ≤ (1225255577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((3440199883/5000000000) ≤ Real.cos (1663/2048) ∧ Real.cos (1663/2048) ≤ (6880399767/10000000000)) ∧ ((7256727847/10000000000) ≤ Real.sin (1663/2048) ∧ Real.sin (1663/2048) ≤ (907090981/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((5195996067/10000000000) ≤ Real.cos (1049/1024) ∧ Real.cos (1049/1024) ≤ (1298999017/2500000000)) ∧ ((534006177/625000000) ≤ Real.sin (1049/1024) ∧ Real.sin (1049/1024) ≤ (8544098833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((232604699/625000000) ≤ Real.cos (609/512) ∧ Real.cos (609/512) ≤ (744335037/2000000000)) ∧ ((9281655769/10000000000) ≤ Real.sin (609/512) ∧ Real.sin (609/512) ≤ (928165577/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((610216221/2500000000) ≤ Real.cos (339/256) ∧ Real.cos (339/256) ≤ (488172977/2000000000)) ∧ ((4848767333/5000000000) ≤ Real.sin (339/256) ∧ Real.sin (339/256) ≤ (9697534667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (11/16) ≤ t) (h4 : t ≤ (451/640)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (451/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (124883/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (128045/262144) := imul_nn (124883/262144) (128045/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (247/512) (1581/262144) (by norm_num) hx2
  have hc2 : (2207649713/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8886719059/10000000000) := cos_encl2 _ (247/512) (isub (2207649713/2500000000) (8886719059/10000000000) (imul_nn (8858578399/10000000000) (1107342439/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-27979547/10000000000) (27979547/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (917149669/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4692687481/10000000000) := sin_encl2 _ (247/512) (iadd (917149669/2000000000) (4692687481/10000000000) (imul_nn (2319587863/5000000000) (46392601/100000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-53427381/10000000000) (53427381/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6110375187/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6283860791/10000000000) := imul_nn (6110375187/10000000000) (6283860791/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (158656527/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3318231923/10000000000) := imul_nn (158656527/500000000) (3318231923/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16110375187/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16283860791/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (158656527/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3318231923/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (791799/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (811785/1048576) := imul_nn (791799/1048576) (811785/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (783/1024) (9993/1048576) (by norm_num) hx3
  have hc3 : (7149955059/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7282232899/10000000000) := cos_encl2 _ (783/1024) (isub (7149955059/10000000000) (7282232899/10000000000) (imul_nn (7215930129/10000000000) (7216257829/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6597507/1000000000) (6597507/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6853747649/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (873950609/1250000000) := sin_encl2 _ (783/1024) (iadd (6853747649/10000000000) (873950609/1250000000) (imul_nn (6922519073/10000000000) (865354181/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2149107/312500000) (2149107/312500000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (39887107/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (131387511/312500000) := imul_nn (39887107/100000000) (131387511/312500000) hp3 hc3 (by norm_num)
  have hi3 : (3823466911/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4036606133/10000000000) := imul_nn (3823466911/10000000000) (4036606133/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20099085887/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20488261143/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6996597451/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (919354757/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (999065/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1024359/1048576) := imul_nn (999065/1048576) (1024359/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (247/256) (12647/1048576) (by norm_num) hx4
  have hc4 : (5595901317/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5794590713/10000000000) := cos_encl2 _ (247/256) (isub (5595901317/10000000000) (5794590713/10000000000) (imul_nn (1423759721/2500000000) (2847726573/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-99137567/10000000000) (99137567/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1630061591/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8288292889/10000000000) := sin_encl2 _ (247/256) (iadd (1630061591/2000000000) (8288292889/10000000000) (imul_nn (4109500747/5000000000) (164391987/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68693539/10000000000) (68693539/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1339662941/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (181081003/625000000) := imul_nn (1339662941/5000000000) (181081003/625000000) hp4 hc4 (by norm_num)
  have hi4 : (3902379583/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4144147433/10000000000) := imul_nn (3902379583/10000000000) (4144147433/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22778411769/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23385557191/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5449488517/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11498985489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2923194649/2500000000) (-2669345129/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (749304671/1000000000) (8103191337/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1339662941/1250000000) (181081003/156250000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3258785821/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9014995013/10000000000) := iadd (3258785821/5000000000) (9014995013/10000000000) (iadd (-2099865943/5000000000) (-2574189179/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15660158091/10000000000) (8239754917/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1149898549/2000000000) (-1277223871/2500000000) hM hI4 (by norm_num)
  have f3 := icmul (3902379583/2500000000) (4144147433/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4192463843/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6619484247/10000000000) := isub (4192463843/10000000000) (6619484247/10000000000) (isub (830762143/400000000) (22229002579/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3258785821/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4192463843/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (451/640) (4194305/8388608) (3258785821/5000000000) (4192463843/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (451/640) ≤ t) (h4 : t ≤ (231/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (451/640) ≤ t ∧ t ≤ (231/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (512179/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (525133/1048576) := imul_nn (512179/1048576) (525133/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1013/2048) (6477/1048576) (by norm_num) hx2
  have hc2 : (2192989777/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4415385797/5000000000) := cos_encl2 _ (1013/2048) (isub (2192989777/2500000000) (4415385797/5000000000) (imul_nn (2200320349/2500000000) (4400724653/5000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1832643/625000000) (1832643/625000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2346297007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4801416777/10000000000) := sin_encl2 _ (1013/2048) (iadd (2346297007/5000000000) (4801416777/10000000000) (imul_nn (2373480057/5000000000) (4747050677/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-543661/100000000) (543661/100000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (189681223/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (124885999/200000000) := imul_nn (189681223/312500000) (124885999/200000000) hp2 hc2 (by norm_num)
  have hi2 : (25367679/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3395115163/10000000000) := imul_nn (25367679/78125000) (3395115163/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (502181223/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (324885999/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (25367679/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3395115163/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (101473/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (103967/131072) := imul_nn (101473/131072) (103967/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1605/2048) (1247/131072) (by norm_num) hx3
  have hc3 : (1403129469/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (71502843/100000000) := cos_encl2 _ (1605/2048) (isub (1403129469/2000000000) (71502843/100000000) (imul_nn (3541402771/5000000000) (7083126103/10000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-67158197/10000000000) (67158197/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6991281621/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7126376759/10000000000) := sin_encl2 _ (1605/2048) (iadd (6991281621/10000000000) (7126376759/10000000000) (imul_nn (441166841/625000000) (1764747231/2500000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-13477567/2000000000) (13477567/2000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (978446277/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (412821977/1000000000) := imul_nn (978446277/2500000000) (412821977/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (12188101/31250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4114416741/10000000000) := imul_nn (12188101/31250000) (4114416741/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4995896061/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (509312993/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (111675863/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (29334109/39062500) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1024257/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1049343/1048576) := imul_nn (1024257/1048576) (1049343/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2025/2048) (12543/1048576) (by norm_num) hx4
  have hc4 : (5396864131/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5597105553/10000000000) := cos_encl2 _ (2025/2048) (isub (5396864131/10000000000) (5597105553/10000000000) (imul_nn (1374197049/2500000000) (343573843/625000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-19984813/2000000000) (19984813/2000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8287147419/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8419258941/10000000000) := sin_encl2 _ (2025/2048) (iadd (8287147419/10000000000) (8419258941/10000000000) (imul_nn (4176452179/5000000000) (4176751001/5000000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-65756939/10000000000) (65756939/10000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2584026581/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (699638361/2500000000) := imul_nn (2584026581/10000000000) (699638361/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1983949261/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (168385219/400000000) := imul_nn (1983949261/5000000000) (168385219/400000000) hp4 hs4 (by norm_num)
  have hS4 : (902704433/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5792768291/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5557576877/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11719162379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp13 rp14 h1 h2
  have hx5 : (594587/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (609125/524288) := imul_nn (594587/524288) (609125/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2351/2048) (7269/524288) (by norm_num) hx5
  have hc5 : (3976756289/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (8460037/20000000) := cos_encl2 _ (2351/2048) (isub (3976756289/10000000000) (8460037/20000000) (imul_nn (4103190191/10000000000) (2051792299/5000000000) pt12.1 hd5.1 (by norm_num)) (imul_px (-63216951/5000000000) (63216951/5000000000) pt12.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9061472337/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9176137251/10000000000) := sin_encl2 _ (2351/2048) (iadd (9061472337/10000000000) (9176137251/10000000000) (imul_nn (9118366557/10000000000) (9119243031/10000000000) pt12.2 hd5.1 (by norm_num)) (imul_px (-2844711/500000000) (2844711/500000000) pt12.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1691223437/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1891722517/10000000000) := imul_nn (1691223437/10000000000) (1891722517/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3853636803/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (164147797/400000000) := imul_nn (3853636803/10000000000) (164147797/400000000) hp5 hs5 (by norm_num)
  have hS5 : (12129417131/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25062795681/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14968790557/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1977857163/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12531397841/10000000000) (-142141607/125000000) hM hS5 (by norm_num)
  have e2 := imul_nn (2109663919/2000000000) (11422125117/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1691223437/2000000000) (1891722517/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6473038939/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4754704571/5000000000) := iadd (6473038939/10000000000) (4754704571/5000000000) (iadd (-991539123/5000000000) (50796557/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17094897269/10000000000) (18092205633/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1977857163/2500000000) (-7016620573/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3853636803/2000000000) (164147797/80000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3593043217/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (673545027/1000000000) := isub (3593043217/10000000000) (673545027/1000000000) (isub (12055758921/5000000000) (5200726857/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6473038939/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3593043217/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (231/320) (3751501/8388608) (6473038939/10000000000) (3593043217/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (11/16) ≤ t) (h4 : t ≤ (231/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (231/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (3901/8192) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4099/8192) := imul_nn (3901/8192) (4099/8192) hT hL2 (by norm_num)
  have hd2 := dtrig _ (125/256) (99/8192) (by norm_num) hx2
  have hc2 : (8774067933/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1777619207/2000000000) := cos_encl2 _ (125/256) (isub (8774067933/10000000000) (1777619207/2000000000) (imul_nn (1766151907/2000000000) (8831404433/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-28345801/5000000000) (28345801/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (916803421/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (239890701/500000000) := sin_encl2 _ (125/256) (iadd (916803421/2000000000) (239890701/500000000) (imul_nn (4690744283/10000000000) (2345543421/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-53363589/5000000000) (53363589/5000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5941163559/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (768770411/1250000000) := imul_nn (5941163559/10000000000) (768770411/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (3103964499/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (331987183/1000000000) := imul_nn (3103964499/10000000000) (331987183/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (15941163559/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2018770411/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3103964499/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (331987183/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (791985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (832079/1048576) := imul_nn (791985/1048576) (832079/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (793/1024) (20047/1048576) (by norm_num) hx3
  have hc3 : (3506654397/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3641001421/5000000000) := cos_encl2 _ (793/1024) (isub (3506654397/5000000000) (3641001421/5000000000) (imul_nn (7147002623/10000000000) (7148309013/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-133693829/10000000000) (133693829/10000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (685503191/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7129637073/10000000000) := sin_encl2 _ (793/1024) (iadd (685503191/1000000000) (7129637073/10000000000) (imul_nn (6991695491/10000000000) (1748243373/2500000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-136663581/10000000000) (136663581/10000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3780438291/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2031188863/5000000000) := imul_nn (3780438291/10000000000) (2031188863/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3695121073/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3977378129/10000000000) := imul_nn (3695121073/10000000000) (3977378129/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (394432037/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10106270507/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1699771393/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7297249959/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (499687/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (524825/524288) := imul_nn (499687/524288) (524825/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2001/2048) (12569/524288) (by norm_num) hx4
  have hc4 : (5394382379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1448349673/2500000000) := cos_encl2 _ (2001/2048) (isub (5394382379/10000000000) (1448349673/2500000000) (imul_nn (5593086679/10000000000) (699336799/1250000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-1987043/100000000) (1987043/100000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (815200377/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8422634009/10000000000) := sin_encl2 _ (2001/2048) (iadd (815200377/1000000000) (8422634009/10000000000) (imul_nn (8286127981/10000000000) (4144254899/5000000000) pt21.2 hd4.1 (by norm_num)) (imul_px (-134124211/10000000000) (134124211/10000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2473334437/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1386944823/5000000000) := imul_nn (2473334437/10000000000) (1386944823/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (467213627/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2016386107/5000000000) := imul_nn (467213627/1250000000) (2016386107/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (22194936287/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1149321533/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2634198647/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11330022173/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2693722343/2500000000) (-77682277/80000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7244046279/10000000000) (8178859757/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (2473334437/2500000000) (1386944823/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1272498931/2000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2391033429/2500000000) := iadd (1272498931/2000000000) (2391033429/2500000000) (iadd (-3530843093/10000000000) (-382856217/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15259018697/10000000000) (16593329633/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2655473947/5000000000) (-288115477/625000000) hM hI4 (by norm_num)
  have f3 := icmul (467213627/312500000) (2016386107/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3737777473/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6953441463/10000000000) := isub (3737777473/10000000000) (6953441463/10000000000) (isub (19868866329/10000000000) (21904277527/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1272498931/2000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3737777473/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (231/320) (8032961/16777216) (1272498931/2000000000) (3737777473/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (231/320) ≤ t) (h4 : t ≤ (473/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (231/320) ≤ t ∧ t ≤ (473/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (524671/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (537217/1048576) := imul_nn (524671/1048576) (537217/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1037/2048) (6273/1048576) (by norm_num) hx2
  have hc2 : (8716046421/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4387115281/5000000000) := cos_encl2 _ (1037/2048) (isub (8716046421/10000000000) (4387115281/5000000000) (imul_nn (1749012049/2000000000) (4372608369/5000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-453341/156250000) (453341/156250000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2398730093/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2451090863/5000000000) := sin_encl2 _ (1037/2048) (iadd (2398730093/5000000000) (2451090863/5000000000) (imul_nn (2424888781/5000000000) (96997287/200000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-817459/156250000) (817459/156250000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1507777521/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6204319393/10000000000) := imul_nn (1507777521/2500000000) (6204319393/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1659812781/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3466366759/10000000000) := imul_nn (1659812781/5000000000) (3466366759/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4007777521/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16204319393/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1659812781/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3466366759/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (25987/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (26621/32768) := imul_nn (25987/32768) (26621/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (411/512) (317/32768) (by norm_num) hx3
  have hc3 : (1375503837/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7017007451/10000000000) := cos_encl2 _ (411/512) (isub (1375503837/2000000000) (7017007451/10000000000) (imul_nn (6947100769/10000000000) (6947425867/10000000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-4348849/625000000) (4348849/625000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1781259543/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3629897271/5000000000) := sin_encl2 _ (411/512) (iadd (1781259543/2500000000) (3629897271/5000000000) (imul_nn (899031009/1250000000) (3596292321/5000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-672099/100000000) (672099/100000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1918364111/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4051272323/10000000000) := imul_nn (1918364111/5000000000) (4051272323/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3974810437/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4191445557/10000000000) := imul_nn (3974810437/10000000000) (4191445557/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9933919153/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5063897929/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7294435999/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1914453079/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (524671/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (537217/524288) := imul_nn (524671/524288) (537217/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1037/1024) (6273/524288) (by norm_num) hx4
  have hc4 : (649236403/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5397256029/10000000000) := cos_encl2 _ (1037/1024) (isub (649236403/1250000000) (5397256029/10000000000) (imul_nn (1059076819/2000000000) (2647881579/5000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-101492871/10000000000) (101492871/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8418653069/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1709197143/2000000000) := sin_encl2 _ (1037/1024) (iadd (8418653069/10000000000) (1709197143/2000000000) (imul_nn (4241007903/5000000000) (4241311489/5000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-63362737/10000000000) (63362737/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2486842851/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1349314329/5000000000) := imul_nn (2486842851/10000000000) (1349314329/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4030863623/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4272993877/10000000000) := imul_nn (4030863623/10000000000) (4272993877/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22354681157/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11477110187/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5662649811/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11930806193/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp13 rp14 h1 h2
  have hx5 : (1218249/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1247543/1048576) := imul_nn (1218249/1048576) (1247543/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (301/256) (14647/1048576) (by norm_num) hx5
  have hc5 : (3718917949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3977148713/10000000000) := cos_encl2 _ (301/256) (isub (3718917949/10000000000) (3977148713/10000000000) (imul_nn (240490351/625000000) (1924110523/5000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-128927667/10000000000) (128927667/10000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2293813353/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4641830689/5000000000) := sin_encl2 _ (301/256) (iadd (2293813353/2500000000) (4641830689/5000000000) (imul_nn (2307251791/2500000000) (4614953813/5000000000) pt27.2 hd5.1 (by norm_num)) (imul_px (-6719219/1250000000) (6719219/1250000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (395392673/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (889317833/5000000000) := imul_nn (395392673/2500000000) (889317833/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (390202529/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (830356239/2000000000) := imul_nn (390202529/1000000000) (830356239/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (23936251849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (618321401/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (951707807/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4020646847/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-618321401/500000000) (-5610059027/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1099222517/1000000000) (5943018621/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (395392673/500000000) (889317833/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (653365061/1000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4779548759/5000000000) := iadd (653365061/1000000000) (4779548759/5000000000) (iadd (-27484057/200000000) (166479797/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17278981803/10000000000) (9139563209/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4020646847/5000000000) (-892226069/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (390202529/200000000) (830356239/400000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (182894219/500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3405146831/5000000000) := isub (182894219/500000000) (3405146831/5000000000) (isub (4883358071/2000000000) (1645026257/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (653365061/1000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (182894219/500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (473/640) (3751501/8388608) (653365061/1000000000) (182894219/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (473/640) ≤ t) (h4 : t ≤ (121/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (473/640) ≤ t ∧ t ≤ (121/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (67101/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68707/131072) := imul_nn (67101/131072) (68707/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1061/2048) (803/131072) (by norm_num) hx2
  have hc2 : (4328641073/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4359060619/5000000000) := cos_encl2 _ (1061/2048) (isub (4328641073/5000000000) (4359060619/5000000000) (imul_nn (2171905043/2500000000) (2171945803/2500000000) pt28.1 hd2.1 (by norm_num)) (imul_px (-15169013/5000000000) (15169013/5000000000) pt28.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4898694201/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (625654609/1250000000) := sin_encl2 _ (1061/2048) (iadd (4898694201/10000000000) (625654609/1250000000) (imul_nn (495191907/1000000000) (4952012003/10000000000) pt28.2 hd2.1 (by norm_num)) (imul_px (-53224869/10000000000) (53224869/10000000000) pt28.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2995223931/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6164644101/10000000000) := imul_nn (2995223931/5000000000) (6164644101/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (847418731/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3539237769/10000000000) := imul_nn (847418731/2500000000) (3539237769/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7995223931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16164644101/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (847418731/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3539237769/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (53199/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (54449/65536) := imul_nn (53199/65536) (54449/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (841/1024) (625/65536) (by norm_num) hx3
  have hc3 : (6742660359/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (860324099/1250000000) := cos_encl2 _ (841/1024) (isub (6742660359/10000000000) (860324099/1250000000) (imul_nn (681247167/1000000000) (6812781481/10000000000) pt29.1 hd3.1 (by norm_num)) (imul_px (-69811311/10000000000) (69811311/10000000000) pt29.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3627470921/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692609113/5000000000) := sin_encl2 _ (841/1024) (iadd (3627470921/5000000000) (3692609113/5000000000) (imul_nn (731991359/1000000000) (3660123239/5000000000) pt29.2 hd3.1 (by norm_num)) (imul_px (-16242937/2500000000) (16242937/2500000000) pt29.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (235093449/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3973667961/10000000000) := imul_nn (235093449/625000000) (3973667961/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2023639583/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (170554359/400000000) := imul_nn (2023639583/5000000000) (170554359/400000000) hp3 hs3 (by norm_num)
  have hS3 : (9875971523/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10069156031/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (743695409/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (975387093/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1074327/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1099625/1048576) := imul_nn (1074327/1048576) (1099625/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2123/2048) (12649/1048576) (by norm_num) hx4
  have hc4 : (4987117891/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1298784643/2500000000) := cos_encl2 _ (2123/2048) (isub (4987117891/10000000000) (1298784643/2500000000) (imul_nn (5090943013/10000000000) (101826269/200000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-51912561/5000000000) (51912561/5000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4272422747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1083538127/1250000000) := sin_encl2 _ (2123/2048) (iadd (4272422747/5000000000) (1083538127/1250000000) (imul_nn (8606262143/10000000000) (8606888367/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-61416649/10000000000) (61416649/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2387839471/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1298784953/5000000000) := imul_nn (2387839471/10000000000) (1298784953/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (511410593/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2167076771/5000000000) := imul_nn (511410593/1250000000) (2167076771/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (22139782517/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1420992623/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5764119417/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6068625143/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp13 rp14 h1 h2
  have hx5 : (623437/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (638131/524288) := imul_nn (623437/524288) (638131/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (77/64) (7347/524288) (by norm_num) hx5
  have hc5 : (692662673/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1862600533/5000000000) := cos_encl2 _ (77/64) (isub (692662673/2000000000) (1862600533/5000000000) (imul_nn (3594080753/10000000000) (1797216839/5000000000) pt31.1 hd5.1 (by norm_num)) (imul_px (-32691847/2500000000) (32691847/2500000000) pt31.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9280382927/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1876407771/2000000000) := sin_encl2 _ (77/64) (iadd (9280382927/10000000000) (1876407771/2000000000) (imul_nn (933075277/1000000000) (2332917253/2500000000) pt31.2 hd5.1 (by norm_num)) (imul_px (-50369843/10000000000) (50369843/10000000000) pt31.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (184108489/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1665961209/10000000000) := imul_nn (184108489/1250000000) (1665961209/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3946734467/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4195776957/10000000000) := imul_nn (3946734467/10000000000) (4195776957/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (23612650429/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24401843177/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15474973301/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16333027243/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12200921589/10000000000) (-172944217/156250000) hM hS5 (by norm_num)
  have e2 := imul_nn (2287394491/2000000000) (12351851853/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (184108489/250000000) (1665961209/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3300195213/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (961322801/1000000000) := iadd (3300195213/5000000000) (961322801/1000000000) (iadd (-381974567/5000000000) (256684393/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17451224457/10000000000) (18453893903/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4083256811/5000000000) (-3626946867/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (3946734467/2000000000) (4195776957/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1863116703/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (688673519/1000000000) := isub (1863116703/5000000000) (688673519/1000000000) (isub (24705118191/10000000000) (1064816301/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3300195213/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1863116703/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (121/160) (3751501/8388608) (3300195213/5000000000) (1863116703/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (231/320) ≤ t) (h4 : t ≤ (121/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (231/320) ≤ t ∧ t ≤ (121/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (65565/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68707/131072) := imul_nn (65565/131072) (68707/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1049/2048) (1571/131072) (by norm_num) hx2
  have hc2 : (4328640461/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (548462011/625000000) := cos_encl2 _ (1049/2048) (isub (4328640461/5000000000) (548462011/625000000) (imul_nn (2179005873/2500000000) (4358324803/5000000000) pt32.1 hd2.1 (by norm_num)) (imul_px (-5874257/1000000000) (5874257/1000000000) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2398097217/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5005498143/10000000000) := sin_encl2 _ (1049/2048) (iadd (2398097217/5000000000) (5005498143/10000000000) (imul_nn (4900670269/10000000000) (1225255577/2500000000) pt32.2 hd2.1 (by norm_num)) (imul_px (-20895167/2000000000) (20895167/2000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (117241677/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (9487777/15625000) := imul_nn (117241677/200000000) (9487777/15625000) hp2 hc2 (by norm_num)
  have hi2 : (405954453/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (865894979/2500000000) := imul_nn (405954453/1250000000) (865894979/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (317241677/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (25112777/15625000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (405954453/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (865894979/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (25987/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (27229/32768) := imul_nn (25987/32768) (27229/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1663/2048) (621/32768) (by norm_num) hx3
  have hc3 : (6741638927/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1754481259/2500000000) := cos_encl2 _ (1663/2048) (isub (6741638927/10000000000) (1754481259/2500000000) (imul_nn (1719791049/2500000000) (6880399767/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-137525269/10000000000) (137525269/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3562515689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7387121167/10000000000) := sin_encl2 _ (1663/2048) (iadd (3562515689/5000000000) (7387121167/10000000000) (imul_nn (7255424697/10000000000) (907090981/1250000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-130393319/10000000000) (130393319/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3633997973/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (783011569/2000000000) := imul_nn (3633997973/10000000000) (783011569/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1920330491/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4121019607/10000000000) := imul_nn (1920330491/5000000000) (4121019607/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (19496081823/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (159897881/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3544148303/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7584599523/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (65565/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (68707/65536) := imul_nn (65565/65536) (68707/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1049/1024) (1571/65536) (by norm_num) hx4
  have hc4 : (2494843903/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2700405713/5000000000) := cos_encl2 _ (1049/1024) (isub (2494843903/5000000000) (2700405713/5000000000) (imul_nn (1298625791/2500000000) (1298999017/2500000000) pt34.1 hd4.1 (by norm_num)) (imul_px (-102407679/5000000000) (102407679/5000000000) pt34.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (52606799/62500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668654953/10000000000) := sin_encl2 _ (1049/1024) (iadd (52606799/62500000) (8668654953/10000000000) (imul_nn (213541099/250000000) (8544098833/10000000000) pt34.2 hd4.1 (by norm_num)) (imul_px (-3113903/250000000) (3113903/250000000) pt34.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (71493163/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1292959081/5000000000) := imul_nn (71493163/312500000) (1292959081/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (6030079/15625000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2075283741/5000000000) := imul_nn (6030079/15625000) (2075283741/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (21783863039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22573153287/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5473773583/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2347033401/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2645291401/2500000000) (-9530440079/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (790276061/1000000000) (554670003/625000000) hT hI4 (by norm_num)
  have e3 := icmul (71493163/78125000) (1292959081/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (647271987/1000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9687952617/10000000000) := iadd (647271987/1000000000) (9687952617/10000000000) (iadd (-1339202497/5000000000) (-655720031/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15725226131/10000000000) (8535473587/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2750429767/5000000000) (-957910377/2000000000) hM hI4 (by norm_num)
  have f3 := icmul (6030079/3906250) (2075283741/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (489063511/1250000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1783701117/2500000000) := isub (489063511/1250000000) (1783701117/2500000000) (isub (641086813/312500000) (5642951677/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (647271987/1000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (489063511/1250000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (121/160) (8032961/16777216) (647271987/1000000000) (489063511/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/16) ≤ t) (h4 : t ≤ (231/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (231/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp35 rp36 h1 h2
  have hx2 : (3901/8192) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4099/8192) := imul_nn (3901/8192) (4099/8192) hT hL2 (by norm_num)
  have hd2 := dtrig _ (125/256) (99/8192) (by norm_num) hx2
  have hc2 : (8774067933/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1777619207/2000000000) := cos_encl2 _ (125/256) (isub (8774067933/10000000000) (1777619207/2000000000) (imul_nn (1766151907/2000000000) (8831404433/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-28345801/5000000000) (28345801/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (916803421/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (239890701/500000000) := sin_encl2 _ (125/256) (iadd (916803421/2000000000) (239890701/500000000) (imul_nn (4690744283/10000000000) (2345543421/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-53363589/5000000000) (53363589/5000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2844638891/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (752297223/1250000000) := imul_nn (2844638891/5000000000) (752297223/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1486183311/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1624366861/5000000000) := imul_nn (1486183311/5000000000) (1624366861/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7844638891/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2002297223/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1486183311/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1624366861/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (791985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (832079/1048576) := imul_nn (791985/1048576) (832079/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (793/1024) (20047/1048576) (by norm_num) hx3
  have hc3 : (3506654397/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3641001421/5000000000) := cos_encl2 _ (793/1024) (isub (3506654397/5000000000) (3641001421/5000000000) (imul_nn (7147002623/10000000000) (7148309013/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-133693829/10000000000) (133693829/10000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (685503191/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7129637073/10000000000) := sin_encl2 _ (793/1024) (iadd (685503191/1000000000) (7129637073/10000000000) (imul_nn (6991695491/10000000000) (1748243373/2500000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-136663581/10000000000) (136663581/10000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (220598239/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3925276701/10000000000) := imul_nn (220598239/625000000) (3925276701/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (172495809/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (480393219/1250000000) := imul_nn (172495809/500000000) (480393219/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (9609424803/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3988730897/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3211141401/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3545939737/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp39 rp40 h1 h2
  have hx4 : (499687/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (524825/524288) := imul_nn (499687/524288) (524825/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2001/2048) (12569/524288) (by norm_num) hx4
  have hc4 : (5394382379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1448349673/2500000000) := cos_encl2 _ (2001/2048) (isub (5394382379/10000000000) (1448349673/2500000000) (imul_nn (5593086679/10000000000) (699336799/1250000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-1987043/100000000) (1987043/100000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (815200377/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8422634009/10000000000) := sin_encl2 _ (2001/2048) (iadd (815200377/1000000000) (8422634009/10000000000) (imul_nn (8286127981/10000000000) (4144254899/5000000000) pt21.2 hd4.1 (by norm_num)) (imul_px (-134124211/10000000000) (134124211/10000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (70876801/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (664071473/2500000000) := imul_nn (70876801/312500000) (664071473/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (3427494209/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (965449/2500000) := imul_nn (3427494209/10000000000) (965449/2500000) hp4 hs4 (by norm_num)
  have hS4 : (10743453619/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22599940377/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9849777011/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5476837737/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1977494783/2000000000) (-4028795107/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1354344339/2000000000) (7907184483/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (70876801/78125000) (664071473/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1489119577/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10474737837/10000000000) := iadd (1489119577/2500000000) (10474737837/10000000000) (iadd (-155787611/500000000) (-150405731/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7386124363/5000000000) (407858299/250000000) hT hS4 (by norm_num)
  have f2 := imul_py (-239611651/500000000) (-3693666379/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3427494209/2500000000) (965449/625000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (603746221/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (462286759/625000000) := isub (603746221/2000000000) (462286759/625000000) (isub (3693183021/2000000000) (1055328249/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1489119577/2500000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (603746221/2000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (231/320) (3846195/8388608) (1489119577/2500000000) (603746221/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (231/320) ≤ t) (h4 : t ≤ (121/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (231/320) ≤ t ∧ t ≤ (121/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp35 rp36 h1 h2
  have hx2 : (65565/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68707/131072) := imul_nn (65565/131072) (68707/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1049/2048) (1571/131072) (by norm_num) hx2
  have hc2 : (4328640461/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (548462011/625000000) := cos_encl2 _ (1049/2048) (isub (4328640461/5000000000) (548462011/625000000) (imul_nn (2179005873/2500000000) (4358324803/5000000000) pt32.1 hd2.1 (by norm_num)) (imul_px (-5874257/1000000000) (5874257/1000000000) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2398097217/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5005498143/10000000000) := sin_encl2 _ (1049/2048) (iadd (2398097217/5000000000) (5005498143/10000000000) (imul_nn (4900670269/10000000000) (1225255577/2500000000) pt32.2 hd2.1 (by norm_num)) (imul_px (-20895167/2000000000) (20895167/2000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5613550793/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (742757857/1250000000) := imul_nn (5613550793/10000000000) (742757857/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (621989313/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (677872487/2000000000) := imul_nn (621989313/2000000000) (677872487/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15613550793/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1992757857/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (621989313/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (677872487/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (25987/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (27229/32768) := imul_nn (25987/32768) (27229/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1663/2048) (621/32768) (by norm_num) hx3
  have hc3 : (6741638927/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1754481259/2500000000) := cos_encl2 _ (1663/2048) (isub (6741638927/10000000000) (1754481259/2500000000) (imul_nn (1719791049/2500000000) (6880399767/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-137525269/10000000000) (137525269/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3562515689/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7387121167/10000000000) := sin_encl2 _ (1663/2048) (iadd (3562515689/5000000000) (7387121167/10000000000) (imul_nn (7255424697/10000000000) (907090981/1250000000) pt33.2 hd3.1 (by norm_num)) (imul_px (-130393319/10000000000) (130393319/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3392849153/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (472866089/1250000000) := imul_nn (3392849153/10000000000) (472866089/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (224112387/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3981939479/10000000000) := imul_nn (224112387/625000000) (3981939479/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9503199973/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1232811973/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6695744757/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3685650957/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp39 rp40 h1 h2
  have hx4 : (65565/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (68707/65536) := imul_nn (65565/65536) (68707/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1049/1024) (1571/65536) (by norm_num) hx4
  have hc4 : (2494843903/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2700405713/5000000000) := cos_encl2 _ (1049/1024) (isub (2494843903/5000000000) (2700405713/5000000000) (imul_nn (1298625791/2500000000) (1298999017/2500000000) pt34.1 hd4.1 (by norm_num)) (imul_px (-102407679/5000000000) (102407679/5000000000) pt34.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (52606799/62500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8668654953/10000000000) := sin_encl2 _ (1049/1024) (iadd (52606799/62500000) (8668654953/10000000000) (imul_nn (213541099/250000000) (8544098833/10000000000) pt34.2 hd4.1 (by norm_num)) (imul_px (-3113903/250000000) (3113903/250000000) pt34.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1048952291/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1238141889/5000000000) := imul_nn (1048952291/5000000000) (1238141889/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3538948293/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3974597137/10000000000) := imul_nn (3538948293/10000000000) (3974597137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1319019033/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11100637673/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (204693861/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11345899051/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (609101/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (638131/524288) := imul_nn (609101/524288) (638131/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (609/512) (14515/524288) (by norm_num) hx5
  have hc5 : (1731642367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3978639361/10000000000) := cos_encl2 _ (609/512) (isub (1731642367/5000000000) (3978639361/10000000000) (imul_nn (372024891/1000000000) (744335037/2000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-16060261/625000000) (16060261/625000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9175063527/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2346172741/2500000000) := sin_encl2 _ (609/512) (iadd (9175063527/10000000000) (2346172741/2500000000) (imul_nn (9278098721/10000000000) (928165577/1000000000) pt41.2 hd5.1 (by norm_num)) (imul_px (-51517597/5000000000) (51517597/5000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (63328877/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1609029783/10000000000) := imul_nn (63328877/500000000) (1609029783/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3355464619/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1897664741/5000000000) := imul_nn (3355464619/10000000000) (1897664741/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (5592720517/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23810305129/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (13590157669/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15141228533/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp45 rp46 h1 h2
  have hx6 : (169531/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (177605/131072) := imul_nn (169531/131072) (177605/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (339/256) (4037/131072) (by norm_num) hx6
  have hc6 : (2141024377/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2739547651/10000000000) := cos_encl2 _ (339/256) (isub (2141024377/10000000000) (2739547651/10000000000) (imul_nn (2439707143/10000000000) (488172977/2000000000) pt44.1 hd6.1 (by norm_num)) (imul_px (-149341383/5000000000) (149341383/5000000000) pt44.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480887833/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4886356489/5000000000) := sin_encl2 _ (339/256) (iadd (480887833/500000000) (4886356489/5000000000) (imul_nn (9692934971/10000000000) (9697534667/10000000000) pt44.2 hd6.1 (by norm_num)) (imul_px (-75178311/10000000000) (75178311/10000000000) pt44.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (69867769/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (999928551/10000000000) := imul_nn (69867769/1000000000) (999928551/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3138549977/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3567017613/10000000000) := imul_nn (3138549977/10000000000) (3567017613/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (11534779879/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (310127921/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8364353823/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9354123073/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2170895447/2000000000) (-8651084909/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (12076035831/10000000000) (3537027787/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (209603307/500000000) (2999785653/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (169175773/312500000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2299319509/2000000000) := iadd (169175773/312500000) (2299319509/2000000000) (iadd (305389649/2500000000) (5497026239/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (333066769/200000000) (18762739221/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-8184857689/10000000000) (-6273265367/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (9415649931/5000000000) (10701052839/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1524498139/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1014537131/1250000000) := isub (1524498139/10000000000) (1014537131/1250000000) (isub (22926603817/10000000000) (2694759691/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (169175773/312500000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1524498139/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (5/8) (121/160) (6123645/16777216) (169175773/312500000) (1524498139/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/16) ≤ t) (h4 : t ≤ (121/160)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (231/320) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (451/640) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (473/640) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (231/320) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      exact bx7 σ t g1 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (11/16) ≤ |s.im| → |s.im| ≤ (121/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c9
end EM

#print axioms EM.RB_T110_c9.zeta_ne_zero_rect
