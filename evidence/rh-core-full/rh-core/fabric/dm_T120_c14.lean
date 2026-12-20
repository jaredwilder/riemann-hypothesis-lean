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

namespace RB_T120_c14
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

theorem pt0 : ((25712213/31250000) ≤ Real.cos (619/1024) ∧ Real.cos (619/1024) ≤ (8227908161/10000000000)) ∧ ((284172163/500000000) ≤ Real.sin (619/1024) ∧ Real.sin (619/1024) ≤ (5683443261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((57515083/100000000) ≤ Real.cos (981/1024) ∧ Real.cos (981/1024) ≤ (5751508301/10000000000)) ∧ ((8180473841/10000000000) ≤ Real.sin (981/1024) ∧ Real.sin (981/1024) ≤ (4090236921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1772130401/5000000000) ≤ Real.cos (2475/2048) ∧ Real.cos (2475/2048) ≤ (3544260803/10000000000)) ∧ ((2337710089/2500000000) ≤ Real.sin (2475/2048) ∧ Real.sin (2475/2048) ≤ (9350840357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1666942109/10000000000) ≤ Real.cos (1437/1024) ∧ Real.cos (1437/1024) ≤ (166694211/1000000000)) ∧ ((9860086409/10000000000) ≤ Real.sin (1437/1024) ∧ Real.sin (1437/1024) ≤ (986008641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1756899/200000000) ≤ Real.cos (3199/2048) ∧ Real.cos (3199/2048) ≤ (87844951/10000000000)) ∧ ((1999922831/2000000000) ≤ Real.sin (3199/2048) ∧ Real.sin (3199/2048) ≤ (2499903539/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-31412009/250000000) ≤ Real.cos (3475/2048) ∧ Real.cos (3475/2048) ≤ (-1256480359/10000000000)) ∧ ((9920748817/10000000000) ≤ Real.sin (3475/2048) ∧ Real.sin (3475/2048) ≤ (4960374409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((8172014333/10000000000) ≤ Real.cos (629/1024) ∧ Real.cos (629/1024) ≤ (4086007167/5000000000)) ∧ ((5763521643/10000000000) ≤ Real.sin (629/1024) ∧ Real.sin (629/1024) ≤ (1440880411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((703378577/1250000000) ≤ Real.cos (1993/2048) ∧ Real.cos (1993/2048) ≤ (5627028617/10000000000)) ∧ ((8266592341/10000000000) ≤ Real.sin (1993/2048) ∧ Real.sin (1993/2048) ≤ (4133296171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((168048141/500000000) ≤ Real.cos (2515/2048) ∧ Real.cos (2515/2048) ≤ (3360962821/10000000000)) ∧ ((2354569081/2500000000) ≤ Real.sin (2515/2048) ∧ Real.sin (2515/2048) ≤ (376731053/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((722536741/5000000000) ≤ Real.cos (365/256) ∧ Real.cos (365/256) ≤ (1445073483/10000000000)) ∧ ((1236879659/1250000000) ≤ Real.sin (365/256) ∧ Real.sin (365/256) ≤ (9895037273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-83026269/5000000000) ≤ Real.cos (3251/2048) ∧ Real.cos (3251/2048) ≤ (-166052537/10000000000)) ∧ ((624913827/625000000) ≤ Real.sin (3251/2048) ∧ Real.sin (3251/2048) ≤ (9998621233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((127113517/156250000) ≤ Real.cos (1271/2048) ∧ Real.cos (1271/2048) ≤ (8135265089/10000000000)) ∧ ((5815278319/10000000000) ≤ Real.sin (1271/2048) ∧ Real.sin (1271/2048) ≤ (72690979/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((5541969421/10000000000) ≤ Real.cos (1007/1024) ∧ Real.cos (1007/1024) ≤ (2770984711/5000000000)) ∧ ((8323855773/10000000000) ≤ Real.sin (1007/1024) ∧ Real.sin (1007/1024) ≤ (4161927887/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((809126903/2500000000) ≤ Real.cos (1271/1024) ∧ Real.cos (1271/1024) ≤ (3236507613/10000000000)) ∧ ((9461766139/10000000000) ≤ Real.sin (1271/1024) ∧ Real.sin (1271/1024) ≤ (473088307/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((1295135261/10000000000) ≤ Real.cos (2951/2048) ∧ Real.cos (2951/2048) ≤ (647567631/5000000000)) ∧ ((9915776553/10000000000) ≤ Real.sin (2951/2048) ∧ Real.sin (2951/2048) ≤ (4957888277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-166007383/5000000000) ≤ Real.cos (3285/2048) ∧ Real.cos (3285/2048) ≤ (-66402953/2000000000)) ∧ ((9994486789/10000000000) ≤ Real.sin (3285/2048) ∧ Real.sin (3285/2048) ≤ (999448679/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((8155093969/10000000000) ≤ Real.cos (79/128) ∧ Real.cos (79/128) ≤ (815509397/1000000000)) ∧ ((5787438323/10000000000) ≤ Real.sin (79/128) ∧ Real.sin (79/128) ≤ (1446859581/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((5582547021/10000000000) ≤ Real.cos (501/512) ∧ Real.cos (501/512) ≤ (2791273511/5000000000)) ∧ ((1659339251/2000000000) ≤ Real.sin (501/512) ∧ Real.sin (501/512) ≤ (129635879/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((824125511/2500000000) ≤ Real.cos (2529/2048) ∧ Real.cos (2529/2048) ≤ (659300409/2000000000)) ∧ ((9441031419/10000000000) ≤ Real.sin (2529/2048) ∧ Real.sin (2529/2048) ≤ (472051571/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((136772519/1000000000) ≤ Real.cos (367/256) ∧ Real.cos (367/256) ≤ (1367725191/10000000000)) ∧ ((9906024823/10000000000) ≤ Real.sin (367/256) ∧ Real.sin (367/256) ≤ (1238253103/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-31130279/1250000000) ≤ Real.cos (817/512) ∧ Real.cos (817/512) ≤ (-249042231/10000000000)) ∧ ((9996898417/10000000000) ≤ Real.sin (817/512) ∧ Real.sin (817/512) ≤ (4998449209/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (69/80) ≤ t) (h4 : t ≤ (141/160)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/80) ≤ t ∧ t ≤ (141/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (9795/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (10013/16384) := imul_nn (9795/16384) (10013/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (619/1024) (109/16384) (by norm_num) hx2
  have hc2 : (8189915081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1653143831/2000000000) := cos_encl2 _ (619/1024) (isub (8189915081/10000000000) (1653143831/2000000000) (imul_nn (329109043/400000000) (8227908161/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18905497/5000000000) (18905497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5628578593/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (717272769/1250000000) := sin_encl2 _ (619/1024) (iadd (5628578593/10000000000) (717272769/1250000000) (imul_nn (1420829371/2500000000) (5683443261/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-54738891/10000000000) (54738891/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5728761347/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1461186861/2500000000) := imul_nn (5728761347/10000000000) (1461186861/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3937132823/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1014377117/2500000000) := imul_nn (3937132823/10000000000) (1014377117/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15728761347/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3961186861/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3937132823/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1014377117/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (993581/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1015507/1048576) := imul_nn (993581/1048576) (1015507/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (981/1024) (10963/1048576) (by norm_num) hx3
  have hc3 : (283283301/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (729629529/1250000000) := cos_encl2 _ (981/1024) (isub (283283301/500000000) (729629529/1250000000) (imul_nn (5751193951/10000000000) (5751508301/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-85527931/10000000000) (85527931/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4059946981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4120303309/5000000000) := sin_encl2 _ (981/1024) (iadd (4059946981/5000000000) (4120303309/5000000000) (imul_nn (4090013369/5000000000) (4090236921/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7516597/1250000000) (7516597/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (803850383/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (52656491/156250000) := imul_nn (803850383/2500000000) (52656491/156250000) hp3 hc3 (by norm_num)
  have hi3 : (460823483/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2378858919/5000000000) := imul_nn (460823483/1000000000) (2378858919/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18944162879/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4803690717/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8545367653/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4407613153/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (156673/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (160127/131072) := imul_nn (156673/131072) (160127/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2475/2048) (1727/131072) (by norm_num) hx4
  have hc4 : (3420746809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3667467143/10000000000) := cos_encl2 _ (2475/2048) (isub (3420746809/10000000000) (3667467143/10000000000) (imul_nn (3543953149/10000000000) (3544260803/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6160317/500000000) (6160317/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9303329619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2349384853/2500000000) := sin_encl2 _ (2475/2048) (iadd (9303329619/10000000000) (2349384853/2500000000) (imul_nn (4675014337/5000000000) (9350840357/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9339811/2000000000) (9339811/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (836861567/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1833734009/10000000000) := imul_nn (836861567/5000000000) (1833734009/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2275993939/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4698770827/10000000000) := imul_nn (2275993939/5000000000) (4698770827/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20617886013/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21048496877/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13097355531/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13513997133/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (727785/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (743703/524288) := imul_nn (727785/524288) (743703/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1437/1024) (7959/524288) (by norm_num) hx5
  have hc5 : (1517068127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (908312009/5000000000) := cos_encl2 _ (1437/1024) (isub (1517068127/10000000000) (908312009/5000000000) (imul_nn (333350007/2000000000) (166694211/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37420477/2500000000) (37420477/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9833645117/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2471347893/2500000000) := sin_encl2 _ (1437/1024) (iadd (9833645117/10000000000) (2471347893/2500000000) (imul_nn (9858950279/10000000000) (986008641/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-12652581/5000000000) (12652581/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (82700579/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (406209637/5000000000) := imul_nn (82700579/1250000000) (406209637/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (34308203/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4420883223/10000000000) := imul_nn (34308203/80000000) (4420883223/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4255898129/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21860916151/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8692940453/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4483720089/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1620087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1655689/1048576) := imul_nn (1620087/1048576) (1655689/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3199/2048) (17801/1048576) (by norm_num) hx6
  have hc6 : (-20481181/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (128800983/5000000000) := cos_encl2 _ (3199/2048) (isub (-20481181/2500000000) (128800983/5000000000) (imul_nn (87832291/10000000000) (87844951/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-33951403/2000000000) (33951403/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9996681939/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2500276361/2500000000) := sin_encl2 _ (3199/2048) (iadd (9996681939/10000000000) (2500276361/2500000000) (imul_nn (9998173227/10000000000) (2499903539/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-186411/1250000000) (186411/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-836141/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (105165597/10000000000) := imul_px (-836141/250000000) (105165597/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3968455263/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2041467771/5000000000) := imul_nn (3968455263/10000000000) (2041467771/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4249209001/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5491520437/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21354336169/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11008907949/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (879937/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (899263/524288) := imul_nn (879937/524288) (899263/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3475/2048) (9663/524288) (by norm_num) hx7
  have hc7 : (-1439326803/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-268355127/2500000000) := cos_encl2 _ (3475/2048) (isub (-1439326803/10000000000) (-268355127/2500000000) (imul_py (-31412009/250000000) (-1256266951/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-182846443/10000000000) (182846443/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9895905997/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9943906643/10000000000) := sin_encl2 _ (3475/2048) (iadd (9895905997/10000000000) (9943906643/10000000000) (imul_nn (4959531911/5000000000) (4960374409/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-926313/400000000) (926313/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-544014603/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-196782311/5000000000) := imul_px (-544014603/10000000000) (-196782311/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (181414389/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (751688971/2000000000) := imul_nn (181414389/500000000) (751688971/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10351015201/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10786258563/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24982623949/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25776260753/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-10786258563/10000000000) (-401101839/400000000) hM hS7 (by norm_num)
  have e2 := imul_nn (5386878289/2500000000) (22715329789/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-3808102221/10000000000) (-1377476177/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1738288093/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (496641573/500000000) := iadd (1738288093/2500000000) (496641573/500000000) (iadd (10761254593/10000000000) (6343891907/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17855501221/10000000000) (9505390359/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12888130377/10000000000) (-484038339/400000000) hM hI7 (by norm_num)
  have f3 := icmul (1269900723/500000000) (5261822797/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3647345711/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1300179327/2000000000) := isub (3647345711/10000000000) (1300179327/2000000000) (isub (1872278731/625000000) (6379782219/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1738288093/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3647345711/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (141/160) (3170597/8388608) (1738288093/2500000000) (3647345711/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (69/80) ≤ t) (h4 : t ≤ (141/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/80) ≤ t ∧ t ≤ (141/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (9795/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (10013/16384) := imul_nn (9795/16384) (10013/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (619/1024) (109/16384) (by norm_num) hx2
  have hc2 : (8189915081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1653143831/2000000000) := cos_encl2 _ (619/1024) (isub (8189915081/10000000000) (1653143831/2000000000) (imul_nn (329109043/400000000) (8227908161/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18905497/5000000000) (18905497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5628578593/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (717272769/1250000000) := sin_encl2 _ (619/1024) (iadd (5628578593/10000000000) (717272769/1250000000) (imul_nn (1420829371/2500000000) (5683443261/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-54738891/10000000000) (54738891/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2833525491/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5781787981/10000000000) := imul_nn (2833525491/5000000000) (5781787981/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3894721927/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (501725137/1250000000) := imul_nn (3894721927/10000000000) (501725137/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7833525491/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15781787981/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3894721927/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (501725137/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (993581/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1015507/1048576) := imul_nn (993581/1048576) (1015507/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (981/1024) (10963/1048576) (by norm_num) hx3
  have hc3 : (283283301/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (729629529/1250000000) := cos_encl2 _ (981/1024) (isub (283283301/500000000) (729629529/1250000000) (imul_nn (5751193951/10000000000) (5751508301/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-85527931/10000000000) (85527931/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4059946981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4120303309/5000000000) := sin_encl2 _ (981/1024) (iadd (4059946981/5000000000) (4120303309/5000000000) (imul_nn (4090013369/5000000000) (4090236921/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7516597/1250000000) (7516597/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3160677583/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3312659983/10000000000) := imul_nn (3160677583/10000000000) (3312659983/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1132451451/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2338372309/5000000000) := imul_nn (1132451451/2500000000) (2338372309/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3765545713/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4773611991/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8424527731/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4345272857/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (156673/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (160127/131072) := imul_nn (156673/131072) (160127/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2475/2048) (1727/131072) (by norm_num) hx4
  have hc4 : (3420746809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3667467143/10000000000) := cos_encl2 _ (2475/2048) (isub (3420746809/10000000000) (3667467143/10000000000) (imul_nn (3543953149/10000000000) (3544260803/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6160317/500000000) (6160317/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9303329619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2349384853/2500000000) := sin_encl2 _ (2475/2048) (iadd (9303329619/10000000000) (2349384853/2500000000) (imul_nn (4675014337/5000000000) (9350840357/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9339811/2000000000) (9339811/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (327571733/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (358888201/2000000000) := imul_nn (327571733/2000000000) (358888201/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4454448073/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4598086201/10000000000) := imul_nn (4454448073/10000000000) (4598086201/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2046558723/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20888888969/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3219743951/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2657726383/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (727785/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (743703/524288) := imul_nn (727785/524288) (743703/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1437/1024) (7959/524288) (by norm_num) hx5
  have hc5 : (1517068127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (908312009/5000000000) := cos_encl2 _ (1437/1024) (isub (1517068127/10000000000) (908312009/5000000000) (imul_nn (333350007/2000000000) (166694211/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37420477/2500000000) (37420477/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9833645117/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2471347893/2500000000) := sin_encl2 _ (1437/1024) (iadd (9833645117/10000000000) (2471347893/2500000000) (imul_nn (9858950279/10000000000) (986008641/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-12652581/5000000000) (12652581/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (322587177/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (396121857/5000000000) := imul_nn (322587177/5000000000) (396121857/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2091012107/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2155547667/5000000000) := imul_nn (2091012107/5000000000) (2155547667/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1319422599/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21681132683/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8530500009/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17599727249/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2625449661/2500000000) (-2473917373/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (2943022503/2000000000) (15509759639/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (322587177/1000000000) (396121857/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7439185641/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9575308717/10000000000) := iadd (7439185641/10000000000) (9575308717/10000000000) (iadd (4213313871/10000000000) (5614090147/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9104015933/5000000000) (19106498177/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8524867887/10000000000) (-3998671879/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (2091012107/1000000000) (2155547667/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2324949477/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3360622497/5000000000) := isub (2324949477/5000000000) (3360622497/5000000000) (isub (3275671953/1250000000) (1726960379/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7439185641/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2324949477/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (33/64) (17/32) (141/160) (7316673/16777216) (7439185641/10000000000) (2324949477/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (141/160) ≤ t) (h4 : t ≤ (57/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/160) ≤ t ∧ t ≤ (57/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (640507/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (647685/1048576) := imul_nn (640507/1048576) (647685/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (629/1024) (3589/1048576) (by norm_num) hx2
  have hc2 : (2038059861/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4095870677/5000000000) := cos_encl2 _ (629/1024) (isub (2038059861/2500000000) (4095870677/5000000000) (imul_nn (7980436/9765625) (4086007167/5000000000) pt26.1 hd2.1 (by norm_num)) (imul_px (-986351/500000000) (986351/500000000) pt26.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (229420689/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5791492301/10000000000) := sin_encl2 _ (629/1024) (iadd (229420689/400000000) (5791492301/10000000000) (imul_nn (2881743941/5000000000) (1440880411/2500000000) pt26.2 hd2.1 (by norm_num)) (imul_px (-27970657/10000000000) (27970657/10000000000) pt26.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2851203813/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5792437227/10000000000) := imul_nn (2851203813/5000000000) (5792437227/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (802387059/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (819040889/2000000000) := imul_nn (802387059/2000000000) (819040889/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7851203813/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15792437227/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (802387059/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (819040889/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1014851/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1025981/1048576) := imul_nn (1014851/1048576) (1025981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1993/2048) (5565/1048576) (by norm_num) hx3
  have hc3 : (558307693/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (88607829/156250000) := cos_encl2 _ (1993/2048) (isub (558307693/1000000000) (88607829/156250000) (imul_nn (5626949369/10000000000) (5627028617/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-43872439/10000000000) (43872439/10000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1029576521/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1659291219/2000000000) := sin_encl2 _ (1993/2048) (iadd (1029576521/1250000000) (1659291219/2000000000) (imul_nn (8266475921/10000000000) (4133296171/5000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-29863753/10000000000) (29863753/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (9901657/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3274097207/10000000000) := imul_nn (9901657/31250000) (3274097207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (934895043/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2394981279/5000000000) := imul_nn (934895043/2000000000) (2394981279/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9435468933/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9533267217/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (868641051/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8885167003/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (320179/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (323661/262144) := imul_nn (320179/262144) (323661/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2515/2048) (1741/262144) (by norm_num) hx4
  have hc4 : (329833827/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (106984789/312500000) := cos_encl2 _ (2515/2048) (isub (329833827/1000000000) (106984789/312500000) (imul_nn (3360888697/10000000000) (3360962821/10000000000) pt28.1 hd4.1 (by norm_num)) (imul_px (-62550427/10000000000) (62550427/10000000000) pt28.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1879149431/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9440597783/10000000000) := sin_encl2 _ (2515/2048) (iadd (1879149431/2000000000) (9440597783/10000000000) (imul_nn (9418068613/10000000000) (376731053/400000000) pt28.2 hd4.1 (by norm_num)) (imul_px (-11160729/5000000000) (11160729/5000000000) pt28.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1613830363/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1711757033/10000000000) := imul_nn (1613830363/10000000000) (1711757033/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2298603237/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4720300017/10000000000) := imul_nn (2298603237/5000000000) (4720300017/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20484768229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20778291467/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1660452123/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (680273351/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1487045/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1503035/1048576) := imul_nn (1487045/1048576) (1503035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (365/256) (7995/1048576) (by norm_num) hx5
  have hc5 : (342396379/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (380129861/2500000000) := cos_encl2 _ (365/256) (isub (342396379/2500000000) (380129861/2500000000) (imul_nn (1445031477/10000000000) (1445073483/10000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-75445961/10000000000) (75445961/10000000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4941865751/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9906055419/10000000000) := sin_encl2 _ (365/256) (iadd (4941865751/5000000000) (9906055419/10000000000) (imul_nn (618421853/625000000) (9895037273/10000000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-5509073/5000000000) (5509073/5000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (298643187/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (42499827/625000000) := imul_nn (298643187/5000000000) (42499827/625000000) hp5 hc5 (by norm_num)
  have hi5 : (2155184209/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (221506219/500000000) := imul_nn (2155184209/5000000000) (221506219/500000000) hp5 hs5 (by norm_num)
  have hS5 : (21082054603/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21458288699/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8796992701/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (90177957/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (206961/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (209167/131072) := imul_nn (206961/131072) (209167/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3251/2048) (1103/131072) (by norm_num) hx6
  have hc6 : (-125096579/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-81906037/10000000000) := cos_encl2 _ (3251/2048) (isub (-125096579/5000000000) (-81906037/10000000000) (imul_py (-83026269/5000000000) (-166046657/10000000000) pt30.1 hd6.1 (by norm_num)) (imul_px (-4207031/500000000) (4207031/500000000) pt30.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9996869831/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000009301/5000000000) := sin_encl2 _ (3251/2048) (iadd (9996869831/10000000000) (5000009301/5000000000) (imul_nn (6248917/6250000) (9998621233/10000000000) pt30.2 hd6.1 (by norm_num)) (imul_nx (-1397369/10000000000) (1397369/10000000000) pt30.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-102140963/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2032177/625000000) := imul_px (-102140963/10000000000) (-2032177/625000000) hp6 hc6 (by norm_num)
  have hi6 : (992132463/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (12757787/31250000) := imul_nn (992132463/2500000000) (12757787/31250000) hp6 hs6 (by norm_num)
  have hS6 : (524497841/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21425773867/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10781257627/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (552952081/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5356443467/5000000000) (-10162145669/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19001966567/10000000000) (9849458943/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-306422889/5000000000) (-6096531/312500000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1535246771/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (373667329/400000000) := iadd (1535246771/2000000000) (373667329/400000000) (iadd (8289079633/10000000000) (9536772217/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3697709779/2000000000) (19082329851/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-552952081/500000000) (-5222171663/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2976397389/1250000000) (38273361/15625000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4437941181/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6330192359/10000000000) := isub (4437941181/10000000000) (6330192359/10000000000) (isub (28932892221/10000000000) (30141371471/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1535246771/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4437941181/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (57/64) (856159/2097152) (1535246771/2000000000) (4437941181/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57/64) ≤ t) (h4 : t ≤ (9/10)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/64) ≤ t ∧ t ≤ (9/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (647321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (654183/1048576) := imul_nn (647321/1048576) (654183/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1271/2048) (3431/1048576) (by norm_num) hx2
  have hc2 : (4058096809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8154293009/10000000000) := cos_encl2 _ (1271/2048) (isub (4058096809/5000000000) (8154293009/10000000000) (imul_nn (4067610769/5000000000) (8135265089/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-237849/125000000) (237849/125000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (289431407/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (730237171/1250000000) := sin_encl2 _ (1271/2048) (iadd (289431407/500000000) (730237171/1250000000) (imul_nn (1453811797/2500000000) (72690979/125000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-3327381/1250000000) (3327381/1250000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2838596971/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2882978621/5000000000) := imul_nn (2838596971/5000000000) (2882978621/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2024542917/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2065423109/5000000000) := imul_nn (2024542917/5000000000) (2065423109/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7838596971/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7882978621/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2024542917/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2065423109/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1025555/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1036781/1048576) := imul_nn (1025555/1048576) (1036781/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1007/1024) (5613/1048576) (by norm_num) hx3
  have hc3 : (1374333159/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2793263403/5000000000) := cos_encl2 _ (1007/1024) (isub (1374333159/2500000000) (2793263403/5000000000) (imul_nn (277094501/500000000) (2770984711/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-5569673/1250000000) (5569673/1250000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8294070497/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (65261889/78125000) := sin_encl2 _ (1007/1024) (iadd (8294070497/10000000000) (65261889/78125000) (imul_nn (1664747303/2000000000) (4161927887/5000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-14833009/5000000000) (14833009/5000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1559934147/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3225383697/10000000000) := imul_nn (1559934147/5000000000) (3225383697/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1176771049/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4822909463/10000000000) := imul_nn (1176771049/2500000000) (4822909463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4699265559/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18991340939/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (875617003/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8953755681/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1294643/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1308365/1048576) := imul_nn (1294643/1048576) (1308365/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1271/1024) (6861/1048576) (by norm_num) hx4
  have hc4 : (793632121/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1649208729/5000000000) := cos_encl2 _ (1271/1024) (isub (793632121/2500000000) (1649208729/5000000000) (imul_nn (3236438329/10000000000) (3236507613/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-12381969/2000000000) (12381969/2000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (944038661/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4741471563/5000000000) := sin_encl2 _ (1271/1024) (iadd (944038661/1000000000) (4741471563/5000000000) (imul_nn (2365390899/2500000000) (473088307/500000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-10588493/5000000000) (10588493/5000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (776625991/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1649209123/10000000000) := imul_nn (776625991/5000000000) (1649209123/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4619047929/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2370736347/5000000000) := imul_nn (4619047929/10000000000) (2370736347/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (10175157109/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10320275031/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13375217959/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (109561827/80000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1502967/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1518857/1048576) := imul_nn (1502967/1048576) (1518857/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2951/2048) (7945/1048576) (by norm_num) hx5
  have hc5 : (243993363/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1370266531/10000000000) := cos_encl2 _ (2951/2048) (isub (243993363/2000000000) (1370266531/10000000000) (imul_nn (323774521/2500000000) (647567631/5000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-75131269/10000000000) (75131269/10000000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4952839377/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (248139743/250000000) := sin_encl2 _ (2951/2048) (iadd (4952839377/5000000000) (248139743/250000000) (imul_nn (123943649/125000000) (4957888277/5000000000) pt34.2 hd5.1 (by norm_num)) (imul_px (-4906583/5000000000) (4906583/5000000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (66504569/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (30640103/500000000) := imul_nn (66504569/1250000000) (30640103/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4319939777/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1109715097/2500000000) := imul_nn (4319939777/10000000000) (1109715097/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2088235077/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10626676061/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2211894717/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18134088763/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1672923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1690917/1048576) := imul_nn (1672923/1048576) (1690917/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3285/2048) (8997/1048576) (by norm_num) hx6
  have hc6 : (-20888477/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-246247769/10000000000) := cos_encl2 _ (3285/2048) (isub (-20888477/500000000) (-246247769/10000000000) (imul_py (-166007383/5000000000) (-332002543/10000000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-42877387/5000000000) (42877387/5000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1248908767/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4998667773/5000000000) := sin_encl2 _ (3285/2048) (iadd (1248908767/1250000000) (4998667773/5000000000) (imul_nn (2498529723/2500000000) (999448679/1000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-712189/2500000000) (712189/2500000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-170553757/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-97754761/10000000000) := imul_px (-170553757/10000000000) (-97754761/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (39663069/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4081396487/10000000000) := imul_nn (39663069/100000000) (4081396487/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (20711797013/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21155597361/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5415366159/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (88861941/40000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10577798681/10000000000) (-5016138339/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19292241941/10000000000) (799757469/400000000) hT hI6 (by norm_num)
  have e3 := icmul (-511661271/5000000000) (-293264283/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3845560359/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9375131481/10000000000) := iadd (3845560359/5000000000) (9375131481/10000000000) (iadd (435722163/500000000) (9961660047/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9223222107/5000000000) (152320301/80000000) hT hS6 (by norm_num)
  have f2 := imul_py (-88861941/80000000) (-10492271933/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (118989207/50000000) (12244189461/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (178013489/400000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (126998777/200000000) := isub (178013489/400000000) (126998777/200000000) (isub (28938716147/10000000000) (120591121/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3845560359/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (178013489/400000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (9/10) (856159/2097152) (3845560359/5000000000) (178013489/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (141/160) ≤ t) (h4 : t ≤ (9/10)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/160) ≤ t ∧ t ≤ (9/10) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (80025/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/131072) := imul_nn (80025/131072) (81767/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (79/128) (871/131072) (by norm_num) hx2
  have hc2 : (1014556901/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8193552671/10000000000) := cos_encl2 _ (79/128) (isub (1014556901/1250000000) (8193552671/10000000000) (imul_nn (8154913909/10000000000) (815509397/1000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-38458701/10000000000) (38458701/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (358319893/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (365101911/625000000) := sin_encl2 _ (79/128) (iadd (358319893/625000000) (365101911/625000000) (imul_nn (289365527/500000000) (1446859581/2500000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-13548063/2500000000) (13548063/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5616220071/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2865654123/5000000000) := imul_nn (5616220071/10000000000) (2865654123/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3967058669/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (817232447/2000000000) := imul_nn (3967058669/10000000000) (817232447/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15616220071/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7865654123/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3967058669/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (817232447/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1015181/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1036915/1048576) := imul_nn (1015181/1048576) (1036915/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (501/512) (10867/1048576) (by norm_num) hx3
  have hc3 : (5496263761/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (708566311/1250000000) := cos_encl2 _ (501/512) (isub (5496263761/10000000000) (708566311/1250000000) (imul_nn (5582247227/10000000000) (2791273511/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-42991733/5000000000) (42991733/5000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (411919777/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4177275711/5000000000) := sin_encl2 _ (501/512) (iadd (411919777/500000000) (4177275711/5000000000) (imul_nn (4148125353/5000000000) (129635879/156250000) pt37.2 hd3.1 (by norm_num)) (imul_px (-28927583/5000000000) (28927583/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (191635873/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3217028877/10000000000) := imul_nn (191635873/625000000) (3217028877/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (574489213/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (592676383/1250000000) := imul_nn (574489213/1250000000) (592676383/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (18682394039/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18948337123/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8562972373/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8827573299/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (1281015/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1308681/1048576) := imul_nn (1281015/1048576) (1308681/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2529/2048) (13833/1048576) (by norm_num) hx4
  have hc4 : (3171667437/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3421049801/10000000000) := cos_encl2 _ (2529/2048) (isub (3171667437/10000000000) (3421049801/10000000000) (imul_nn (3296215193/10000000000) (659300409/2000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-31136939/2500000000) (31136939/2500000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2349180463/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4742259729/5000000000) := sin_encl2 _ (2529/2048) (iadd (2349180463/2500000000) (4742259729/5000000000) (imul_nn (944020989/1000000000) (472051571/500000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-21744019/5000000000) (21744019/5000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1518599091/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (418468101/2500000000) := imul_nn (1518599091/10000000000) (418468101/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4499164413/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (290040271/625000000) := imul_nn (4499164413/10000000000) (290040271/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2020099313/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20622209527/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6531068393/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2693643527/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (1487213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1519251/1048576) := imul_nn (1487213/1048576) (1519251/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (367/256) (16019/1048576) (by norm_num) hx5
  have hc5 : (304058037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (151905863/1000000000) := cos_encl2 _ (367/256) (isub (304058037/2500000000) (151905863/1000000000) (imul_nn (1367565587/10000000000) (1367725191/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-151333439/10000000000) (151333439/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1976794851/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4963459719/5000000000) := sin_encl2 _ (367/256) (iadd (1976794851/2000000000) (4963459719/5000000000) (imul_nn (9904868869/10000000000) (1238253103/1250000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-10447307/5000000000) (10447307/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (517235697/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (331236579/5000000000) := imul_nn (517235697/10000000000) (331236579/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (840685609/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1082301489/2500000000) := imul_nn (840685609/2000000000) (1082301489/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (20718228827/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4256936537/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17265564831/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17797423591/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (1655515/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1690917/1048576) := imul_nn (1655515/1048576) (1690917/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (817/512) (17701/1048576) (by norm_num) hx6
  have hc6 : (-83559953/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-80249213/10000000000) := cos_encl2 _ (817/512) (isub (-83559953/2000000000) (-80249213/10000000000) (imul_py (-31130279/1250000000) (-124503373/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-168757533/10000000000) (168757533/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9991269939/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000551249/5000000000) := sin_encl2 _ (817/512) (iadd (9991269939/10000000000) (5000551249/5000000000) (imul_nn (9995474019/10000000000) (4998449209/5000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-52551/125000000) (52551/125000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1326857/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-19361/6250000) := imul_px (-1326857/80000000) (-19361/6250000) hp6 hc6 (by norm_num)
  have hi6 : (3856805057/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1985106553/5000000000) := imul_nn (3856805057/10000000000) (1985106553/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (10276185851/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4250741017/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (660074059/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21767636697/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10294763401/10000000000) (-1926784847/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18614088463/10000000000) (4897718257/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-3980571/40000000) (-58083/3125000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (915522789/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9771083193/10000000000) := iadd (915522789/1250000000) (9771083193/10000000000) (iadd (4159662531/5000000000) (9956948793/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9055888781/5000000000) (19128334577/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-5271849513/5000000000) (-1980222177/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (11570415171/5000000000) (5955319659/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4191609811/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6531203261/10000000000) := isub (4191609811/10000000000) (6531203261/10000000000) (isub (28012888447/10000000000) (29672033603/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (915522789/1250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4191609811/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (9/10) (3330089/8388608) (915522789/1250000000) (4191609811/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (69/80) ≤ t) (h4 : t ≤ (141/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/80) ≤ t ∧ t ≤ (141/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (9795/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (10013/16384) := imul_nn (9795/16384) (10013/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (619/1024) (109/16384) (by norm_num) hx2
  have hc2 : (8189915081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1653143831/2000000000) := cos_encl2 _ (619/1024) (isub (8189915081/10000000000) (1653143831/2000000000) (imul_nn (329109043/400000000) (8227908161/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-18905497/5000000000) (18905497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5628578593/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (717272769/1250000000) := sin_encl2 _ (619/1024) (iadd (5628578593/10000000000) (717272769/1250000000) (imul_nn (1420829371/2500000000) (5683443261/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-54738891/10000000000) (54738891/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (277280877/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5719506439/10000000000) := imul_nn (277280877/500000000) (5719506439/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (476408239/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (794112869/2000000000) := imul_nn (476408239/1250000000) (794112869/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (777280877/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15719506439/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (476408239/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (794112869/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (993581/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1015507/1048576) := imul_nn (993581/1048576) (1015507/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (981/1024) (10963/1048576) (by norm_num) hx3
  have hc3 : (283283301/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (729629529/1250000000) := cos_encl2 _ (981/1024) (isub (283283301/500000000) (729629529/1250000000) (imul_nn (5751193951/10000000000) (5751508301/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-85527931/10000000000) (85527931/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4059946981/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4120303309/5000000000) := sin_encl2 _ (981/1024) (iadd (4059946981/5000000000) (4120303309/5000000000) (imul_nn (4090013369/5000000000) (4090236921/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7516597/1250000000) (7516597/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3054007943/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3256280791/10000000000) := imul_nn (3054007943/10000000000) (3256280791/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (875385897/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1149287411/2500000000) := imul_nn (875385897/2000000000) (1149287411/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (18599625483/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1897578723/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8188195397/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8567713989/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (156673/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (160127/131072) := imul_nn (156673/131072) (160127/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2475/2048) (1727/131072) (by norm_num) hx4
  have hc4 : (3420746809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3667467143/10000000000) := cos_encl2 _ (2475/2048) (isub (3420746809/10000000000) (3667467143/10000000000) (imul_nn (3543953149/10000000000) (3544260803/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6160317/500000000) (6160317/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9303329619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2349384853/2500000000) := sin_encl2 _ (2475/2048) (iadd (9303329619/10000000000) (2349384853/2500000000) (imul_nn (4675014337/5000000000) (9350840357/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9339811/2000000000) (9339811/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1568418827/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (877994911/5000000000) := imul_nn (1568418827/10000000000) (877994911/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4265594077/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4499558663/10000000000) := imul_nn (4265594077/10000000000) (4499558663/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2016804431/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5182944263/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6226894737/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3266818163/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (727785/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (743703/524288) := imul_nn (727785/524288) (743703/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1437/1024) (7959/524288) (by norm_num) hx5
  have hc5 : (1517068127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (908312009/5000000000) := cos_encl2 _ (1437/1024) (isub (1517068127/10000000000) (908312009/5000000000) (imul_nn (333350007/2000000000) (166694211/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37420477/2500000000) (37420477/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9833645117/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2471347893/2500000000) := sin_encl2 _ (1437/1024) (iadd (9833645117/10000000000) (2471347893/2500000000) (imul_nn (9858950279/10000000000) (986008641/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-12652581/5000000000) (12652581/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (153381959/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (772569161/10000000000) := imul_nn (153381959/2500000000) (772569161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1988445643/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (262752109/625000000) := imul_nn (1988445643/5000000000) (262752109/625000000) hp5 hs5 (by norm_num)
  have hS5 : (10390786073/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21504346213/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (410767019/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4317826599/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6 : (1620087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1655689/1048576) := imul_nn (1620087/1048576) (1655689/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3199/2048) (17801/1048576) (by norm_num) hx6
  have hc6 : (-20481181/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (128800983/5000000000) := cos_encl2 _ (3199/2048) (isub (-20481181/2500000000) (128800983/5000000000) (imul_nn (87832291/10000000000) (87844951/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-33951403/2000000000) (33951403/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9996681939/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2500276361/2500000000) := sin_encl2 _ (3199/2048) (iadd (9996681939/10000000000) (2500276361/2500000000) (imul_nn (9998173227/10000000000) (2499903539/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-186411/1250000000) (186411/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-15812201/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (19887789/2000000000) := imul_px (-15812201/5000000000) (19887789/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (729752557/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (772120943/2000000000) := imul_nn (729752557/2000000000) (772120943/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (648435867/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10801892579/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4015888709/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21131911111/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10126774293/10000000000) (-4539051069/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (17318520057/10000000000) (18622496667/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-47436603/2500000000) (59663367/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (875249919/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (10141028199/10000000000) := iadd (875249919/1250000000) (10141028199/10000000000) (iadd (1797936441/2500000000) (9544394529/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17896829929/10000000000) (19038335671/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4952791667/5000000000) (-175695131/200000000) hM hI6 (by norm_num)
  have f3 := icmul (2189257671/1000000000) (2316362829/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3517958189/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1410268459/2000000000) := isub (3517958189/10000000000) (1410268459/2000000000) (isub (26681586479/10000000000) (5788783801/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (875249919/1250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3517958189/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (141/160) (404769/1048576) (875249919/1250000000) (3517958189/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (141/160) ≤ t) (h4 : t ≤ (9/10)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/160) ≤ t ∧ t ≤ (9/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (80025/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/131072) := imul_nn (80025/131072) (81767/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (79/128) (871/131072) (by norm_num) hx2
  have hc2 : (1014556901/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8193552671/10000000000) := cos_encl2 _ (79/128) (isub (1014556901/1250000000) (8193552671/10000000000) (imul_nn (8154913909/10000000000) (815509397/1000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-38458701/10000000000) (38458701/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (358319893/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (365101911/625000000) := sin_encl2 _ (79/128) (iadd (358319893/625000000) (365101911/625000000) (imul_nn (289365527/500000000) (1446859581/2500000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-13548063/2500000000) (13548063/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5495875833/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5669570473/10000000000) := imul_nn (5495875833/10000000000) (5669570473/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (31056421/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4042146009/10000000000) := imul_nn (31056421/80000000) (4042146009/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15495875833/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15669570473/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (31056421/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4042146009/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1015181/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1036915/1048576) := imul_nn (1015181/1048576) (1036915/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (501/512) (10867/1048576) (by norm_num) hx3
  have hc3 : (5496263761/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (708566311/1250000000) := cos_encl2 _ (501/512) (isub (5496263761/10000000000) (708566311/1250000000) (imul_nn (5582247227/10000000000) (2791273511/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-42991733/5000000000) (42991733/5000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (411919777/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4177275711/5000000000) := sin_encl2 _ (501/512) (iadd (411919777/500000000) (4177275711/5000000000) (imul_nn (4148125353/5000000000) (129635879/156250000) pt37.2 hd3.1 (by norm_num)) (imul_px (-28927583/5000000000) (28927583/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (92584179/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (158113863/500000000) := imul_nn (92584179/312500000) (158113863/500000000) hp3 hc3 (by norm_num)
  have hi3 : (4440806311/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4660715513/10000000000) := imul_nn (4440806311/10000000000) (4660715513/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18458569561/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18831847733/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1040357367/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4351430761/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (1281015/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1308681/1048576) := imul_nn (1281015/1048576) (1308681/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2529/2048) (13833/1048576) (by norm_num) hx4
  have hc4 : (3171667437/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3421049801/10000000000) := cos_encl2 _ (2529/2048) (isub (3171667437/10000000000) (3421049801/10000000000) (imul_nn (3296215193/10000000000) (659300409/2000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-31136939/2500000000) (31136939/2500000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2349180463/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4742259729/5000000000) := sin_encl2 _ (2529/2048) (iadd (2349180463/2500000000) (4742259729/5000000000) (imul_nn (944020989/1000000000) (472051571/500000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-21744019/5000000000) (21744019/5000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (363553867/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (819002379/5000000000) := imul_nn (363553867/2500000000) (819002379/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4308414591/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (908240973/2000000000) := imul_nn (4308414591/10000000000) (908240973/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (19912785029/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20469852491/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12631273527/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13244066387/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (1487213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1519251/1048576) := imul_nn (1487213/1048576) (1519251/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (367/256) (16019/1048576) (by norm_num) hx5
  have hc5 : (304058037/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (151905863/1000000000) := cos_encl2 _ (367/256) (isub (304058037/2500000000) (151905863/1000000000) (imul_nn (1367565587/10000000000) (1367725191/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-151333439/10000000000) (151333439/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1976794851/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4963459719/5000000000) := sin_encl2 _ (367/256) (iadd (1976794851/2000000000) (4963459719/5000000000) (imul_nn (9904868869/10000000000) (1238253103/1250000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-10447307/5000000000) (10447307/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (61483089/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (646021323/10000000000) := imul_nn (61483089/1250000000) (646021323/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1998622617/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (263855913/625000000) := imul_nn (1998622617/5000000000) (263855913/625000000) hp5 hs5 (by norm_num)
  have hS5 : (20404649741/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10557936907/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16628518761/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3493152199/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6 : (1655515/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1690917/1048576) := imul_nn (1655515/1048576) (1690917/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (817/512) (17701/1048576) (by norm_num) hx6
  have hc6 : (-83559953/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-80249213/10000000000) := cos_encl2 _ (817/512) (isub (-83559953/2000000000) (-80249213/10000000000) (imul_py (-31130279/1250000000) (-124503373/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-168757533/10000000000) (168757533/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9991269939/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000551249/5000000000) := sin_encl2 _ (817/512) (iadd (9991269939/10000000000) (5000551249/5000000000) (imul_nn (9995474019/10000000000) (4998449209/5000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-52551/125000000) (52551/125000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-80639073/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-29290753/10000000000) := imul_px (-80639073/5000000000) (-29290753/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3646787419/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1930301789/5000000000) := imul_nn (3646787419/10000000000) (1930301789/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4048674319/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21086583061/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1013765309/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21326364573/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-988433581/1000000000) (-138382423/156250000) hM hS6 (by norm_num)
  have e2 := imul_nn (17867613571/10000000000) (4798432029/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-241917219/2500000000) (-87872259/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1403121777/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (5080754263/5000000000) := iadd (1403121777/2000000000) (5080754263/5000000000) (iadd (7983277761/10000000000) (2584313261/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8919735609/5000000000) (3795584951/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4998366697/5000000000) (-8870446453/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (10940362257/5000000000) (5790905367/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3546296203/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1418786727/2000000000) := isub (3546296203/10000000000) (1418786727/2000000000) (isub (26709917671/10000000000) (28974658149/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1403121777/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3546296203/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (9/10) (404769/1048576) (1403121777/2000000000) (3546296203/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (69/80) ≤ t) (h4 : t ≤ (9/10)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (141/160) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g4 | g4
      · 
        rcases le_total t (57/64) with g5 | g5
        · 
          exact bx2 σ t h1 g4 g2 g5
        · 
          exact bx3 σ t h1 g4 g5 h4
      · 
        exact bx4 σ t g4 g1 g2 h4
  · 
    rcases le_total t (141/160) with g6 | g6
    · 
      exact bx5 σ t g1 h2 h3 g6
    · 
      exact bx6 σ t g1 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (69/80) ≤ |s.im| → |s.im| ≤ (9/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c14
end EM

#print axioms EM.RB_T120_c14.zeta_ne_zero_rect
