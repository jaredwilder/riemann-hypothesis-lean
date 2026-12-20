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

namespace RB_T120_c21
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

theorem pt0 : ((7862896787/10000000000) ≤ Real.cos (341/512) ∧ Real.cos (341/512) ≤ (1965724197/2500000000)) ∧ ((6178580267/10000000000) ≤ Real.sin (341/512) ∧ Real.sin (341/512) ≤ (1544645067/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4926499533/10000000000) ≤ Real.cos (1081/1024) ∧ Real.cos (1081/1024) ≤ (2463249767/5000000000)) ∧ ((8702275699/10000000000) ≤ Real.sin (1081/1024) ∧ Real.sin (1081/1024) ≤ (87022757/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((295628647/1250000000) ≤ Real.cos (341/256) ∧ Real.cos (341/256) ≤ (2365029177/10000000000)) ∧ ((4858153893/5000000000) ≤ Real.sin (341/256) ∧ Real.sin (341/256) ≤ (9716307787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((244071841/10000000000) ≤ Real.cos (3167/2048) ∧ Real.cos (3167/2048) ≤ (122035921/5000000000)) ∧ ((9997021003/10000000000) ≤ Real.sin (3167/2048) ∧ Real.sin (3167/2048) ≤ (2499255251/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-375778789/2500000000) ≤ Real.cos (1763/1024) ∧ Real.cos (1763/1024) ≤ (-300623031/2000000000)) ∧ ((9886386843/10000000000) ≤ Real.sin (1763/1024) ∧ Real.sin (1763/1024) ≤ (2471596711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2948713321/10000000000) ≤ Real.cos (1915/1024) ∧ Real.cos (1915/1024) ≤ (-73717833/250000000)) ∧ ((9555369681/10000000000) ≤ Real.sin (1915/1024) ∧ Real.sin (1915/1024) ≤ (4777684841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-165748029/400000000) ≤ Real.cos (1023/512) ∧ Real.cos (1023/512) ≤ (-1035925181/2500000000)) ∧ ((9101084787/10000000000) ≤ Real.sin (1023/512) ∧ Real.sin (1023/512) ≤ (2275271197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3911759569/5000000000) ≤ Real.cos (1377/2048) ∧ Real.cos (1377/2048) ≤ (7823519139/10000000000)) ∧ ((3114183211/5000000000) ≤ Real.sin (1377/2048) ∧ Real.sin (1377/2048) ≤ (6228366423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((1209252447/2500000000) ≤ Real.cos (2183/2048) ∧ Real.cos (2183/2048) ≤ (4837009789/10000000000)) ∧ ((1094041649/1250000000) ≤ Real.sin (2183/2048) ∧ Real.sin (2183/2048) ≤ (8752333193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((1118365753/5000000000) ≤ Real.cos (2755/2048) ∧ Real.cos (2755/2048) ≤ (2236731507/10000000000)) ∧ ((9746642097/10000000000) ≤ Real.sin (2755/2048) ∧ Real.sin (2755/2048) ≤ (4873321049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((23181891/2500000000) ≤ Real.cos (1599/1024) ∧ Real.cos (1599/1024) ≤ (18545513/2000000000)) ∧ ((999957007/1000000000) ≤ Real.sin (1599/1024) ∧ Real.sin (1599/1024) ≤ (9999570071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-835922121/5000000000) ≤ Real.cos (3561/2048) ∧ Real.cos (3561/2048) ≤ (-1671844241/10000000000)) ∧ ((9859256403/10000000000) ≤ Real.sin (3561/2048) ∧ Real.sin (3561/2048) ≤ (2464814101/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-3120853911/10000000000) ≤ Real.cos (3867/2048) ∧ Real.cos (3867/2048) ≤ (-312085391/1000000000)) ∧ ((2375135139/2500000000) ≤ Real.sin (3867/2048) ∧ Real.sin (3867/2048) ≤ (9500540557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-4320654663/10000000000) ≤ Real.cos (1033/512) ∧ Real.cos (1033/512) ≤ (-2160327331/5000000000)) ∧ ((9018422439/10000000000) ≤ Real.sin (1033/512) ∧ Real.sin (1033/512) ≤ (225460561/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (153/160) ≤ t) (h4 : t ≤ (309/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/160) ≤ t ∧ t ≤ (309/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (347451/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (350917/524288) := imul_nn (347451/524288) (350917/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (341/512) (1733/524288) (by norm_num) hx2
  have hc2 : (1568486187/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1576663937/2000000000) := cos_encl2 _ (341/512) (isub (1568486187/2000000000) (1576663937/2000000000) (imul_nn (982856729/1250000000) (1965724197/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20422897/10000000000) (20422897/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6152556217/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1551142641/2500000000) := sin_encl2 _ (341/512) (iadd (6152556217/10000000000) (1551142641/2500000000) (imul_nn (6178546513/10000000000) (1544645067/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3248787/1250000000) (3248787/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5515486311/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2787175061/5000000000) := imul_nn (5515486311/10000000000) (2787175061/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4327017971/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (877458991/2000000000) := imul_nn (4327017971/10000000000) (877458991/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15515486311/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7787175061/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4327017971/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (877458991/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (275377/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (278095/262144) := imul_nn (275377/262144) (278095/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1081/1024) (1359/262144) (by norm_num) hx3
  have hc3 : (4881319223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2485806821/5000000000) := cos_encl2 _ (1081/1024) (isub (4881319223/10000000000) (2485806821/5000000000) (imul_nn (4926433331/10000000000) (2463249767/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11278527/2500000000) (11278527/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (867661893/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8727815529/10000000000) := sin_encl2 _ (1081/1024) (iadd (867661893/1000000000) (8727815529/10000000000) (imul_nn (8702158759/10000000000) (87022757/100000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25539829/10000000000) (25539829/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2794145261/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (179397707/625000000) := imul_nn (2794145261/10000000000) (179397707/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2483317783/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1259752029/2500000000) := imul_nn (2483317783/5000000000) (1259752029/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4577407893/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9222356717/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9293653537/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9426303071/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1389805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1403667/1048576) := imul_nn (1389805/1048576) (1403667/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (341/256) (6931/1048576) (by norm_num) hx4
  have hc4 : (92030141/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1214626581/5000000000) := cos_encl2 _ (341/256) (isub (92030141/400000000) (1214626581/5000000000) (imul_nn (236497751/1000000000) (2365029177/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12844797/2000000000) (12844797/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4850231441/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9731940433/10000000000) := sin_encl2 _ (341/256) (iadd (4850231441/5000000000) (9731940433/10000000000) (imul_nn (1214511941/1250000000) (9716307787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7816323/5000000000) (7816323/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1137984641/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1214626871/10000000000) := imul_nn (1137984641/10000000000) (1214626871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (119949591/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4865971377/10000000000) := imul_nn (119949591/250000000) (4865971377/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19447616213/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3931868061/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14091637177/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (893267153/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1613401/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1629607/1048576) := imul_nn (1613401/1048576) (1629607/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3167/2048) (8103/1048576) (by norm_num) hx5
  have hc5 : (166811343/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (80331263/2500000000) := cos_encl2 _ (3167/2048) (isub (166811343/10000000000) (80331263/2500000000) (imul_nn (244064553/10000000000) (122035921/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7725321/1000000000) (7725321/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998967283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (99989071/100000000) := sin_encl2 _ (3167/2048) (iadd (1998967283/2000000000) (99989071/100000000) (imul_nn (9996722511/10000000000) (2499255251/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-117881/625000000) (117881/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (18417037/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (35925247/2500000000) := imul_nn (18417037/2500000000) (35925247/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4413974983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (447164893/1000000000) := imul_nn (4413974983/10000000000) (447164893/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (19521284361/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19803041293/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (28915019/15625000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9381961689/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1796411/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1814213/1048576) := imul_nn (1796411/1048576) (1814213/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1763/1024) (8901/1048576) (by norm_num) hx6
  have hc6 : (-317407457/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141913887/1000000000) := cos_encl2 _ (1763/1024) (isub (-317407457/2000000000) (-141913887/1000000000) (imul_py (-375778789/2500000000) (-1503060999/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-83922129/10000000000) (83922129/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9873271223/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899146271/10000000000) := sin_encl2 _ (1763/1024) (iadd (9873271223/10000000000) (9899146271/10000000000) (imul_nn (197720613/200000000) (2471596711/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-12759427/10000000000) (12759427/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-10123523/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-114261463/2000000000) := imul_px (-10123523/156250000) (-114261463/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1987357333/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (404131087/1000000000) := imul_nn (1987357333/5000000000) (404131087/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (18873378889/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9615866989/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11240163413/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2850654281/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1951165/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1970755/1048576) := imul_nn (1951165/1048576) (1970755/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1915/1024) (9795/1048576) (by norm_num) hx7
  have hc7 : (-1518986161/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-714831417/2500000000) := cos_encl2 _ (1915/1024) (isub (-1518986161/5000000000) (-714831417/2500000000) (imul_py (-2948713321/10000000000) (-2948584669/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-89259001/10000000000) (89259001/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9527408147/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9582914321/10000000000) := sin_encl2 _ (1915/1024) (iadd (9527408147/10000000000) (9582914321/10000000000) (imul_nn (4777476393/5000000000) (4777684841/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27544639/10000000000) (27544639/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-574123021/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1064417783/10000000000) := imul_px (-574123021/5000000000) (-1064417783/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3546690317/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (362200253/1000000000) := imul_nn (3546690317/10000000000) (362200253/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (17725132847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3633463239/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26027017143/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13213618389/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (521177/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (526375/262144) := imul_nn (521177/262144) (526375/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1023/512) (2599/262144) (by norm_num) hx8
  have hc8 : (-529241563/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4053265291/10000000000) := cos_encl2 _ (1023/512) (isub (-529241563/1250000000) (-4053265291/10000000000) (imul_py (-165748029/400000000) (-414349707/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-90231779/10000000000) (90231779/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9059555191/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9142167087/10000000000) := sin_encl2 _ (1023/512) (iadd (9059555191/10000000000) (9142167087/10000000000) (imul_nn (910063749/1000000000) (2275271197/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-41082299/10000000000) (41082299/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-748460899/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1409952349/10000000000) := imul_px (-748460899/5000000000) (-1409952349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (787854989/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1616122739/5000000000) := imul_nn (787854989/2500000000) (1616122739/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (16228211049/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8378681923/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29178437099/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1853717641/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-8378681923/10000000000) (-63898581/80000000) hM hS8 (by norm_num)
  have e2 := imul_nn (1116075219/400000000) (14319968777/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-748460899/625000000) (-1409952349/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (943478021/1250000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9372996137/10000000000) := iadd (943478021/1250000000) (9372996137/10000000000) (iadd (2440399819/1250000000) (20652614929/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3103645363/2000000000) (2022666183/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1853717641/1250000000) (-14361262009/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (787854989/312500000) (1616122739/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (160861/400000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (181240967/312500000) := isub (160861/400000) (181240967/312500000) (isub (3734936103/1250000000) (242273989/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (943478021/1250000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (160861/400000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (65/128) (309/320) (1482911/4194304) (943478021/1250000000) (160861/400000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (153/160) ≤ t) (h4 : t ≤ (309/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/160) ≤ t ∧ t ≤ (309/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (347451/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (350917/524288) := imul_nn (347451/524288) (350917/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (341/512) (1733/524288) (by norm_num) hx2
  have hc2 : (1568486187/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1576663937/2000000000) := cos_encl2 _ (341/512) (isub (1568486187/2000000000) (1576663937/2000000000) (imul_nn (982856729/1250000000) (1965724197/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20422897/10000000000) (20422897/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6152556217/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1551142641/2500000000) := sin_encl2 _ (341/512) (iadd (6152556217/10000000000) (1551142641/2500000000) (imul_nn (6178546513/10000000000) (1544645067/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3248787/1250000000) (3248787/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5485699761/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2772122611/5000000000) := imul_nn (5485699761/10000000000) (2772122611/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (215182489/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4363600879/10000000000) := imul_nn (215182489/500000000) (4363600879/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15485699761/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7772122611/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (215182489/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4363600879/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (275377/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (278095/262144) := imul_nn (275377/262144) (278095/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1081/1024) (1359/262144) (by norm_num) hx3
  have hc3 : (4881319223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2485806821/5000000000) := cos_encl2 _ (1081/1024) (isub (4881319223/10000000000) (2485806821/5000000000) (imul_nn (4926433331/10000000000) (2463249767/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11278527/2500000000) (11278527/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (867661893/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8727815529/10000000000) := sin_encl2 _ (1081/1024) (iadd (867661893/1000000000) (8727815529/10000000000) (imul_nn (8702158759/10000000000) (87022757/100000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25539829/10000000000) (25539829/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (86570809/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1422916357/5000000000) := imul_nn (86570809/312500000) (1422916357/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4924189619/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4995943921/10000000000) := imul_nn (4924189619/10000000000) (4995943921/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18255965649/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1149379871/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9227839399/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (11699431/12500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (1389805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1403667/1048576) := imul_nn (1389805/1048576) (1403667/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (341/256) (6931/1048576) (by norm_num) hx4
  have hc4 : (92030141/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1214626581/5000000000) := cos_encl2 _ (341/256) (isub (92030141/400000000) (1214626581/5000000000) (imul_nn (236497751/1000000000) (2365029177/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12844797/2000000000) (12844797/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4850231441/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9731940433/10000000000) := sin_encl2 _ (341/256) (iadd (4850231441/5000000000) (9731940433/10000000000) (imul_nn (1214511941/1250000000) (9716307787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7816323/5000000000) (7816323/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1125726227/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1201543071/10000000000) := imul_nn (1125726227/10000000000) (1201543071/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2373149789/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (75211809/156250000) := imul_nn (2373149789/5000000000) (75211809/156250000) hp4 hs4 (by norm_num)
  have hS4 : (4845422969/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19591621007/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13974138977/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (442909393/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (1613401/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1629607/1048576) := imul_nn (1613401/1048576) (1629607/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3167/2048) (8103/1048576) (by norm_num) hx5
  have hc5 : (166811343/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (80331263/2500000000) := cos_encl2 _ (3167/2048) (isub (166811343/10000000000) (80331263/2500000000) (imul_nn (244064553/10000000000) (122035921/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7725321/1000000000) (7725321/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998967283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (99989071/100000000) := sin_encl2 _ (3167/2048) (iadd (1998967283/2000000000) (99989071/100000000) (imul_nn (9996722511/10000000000) (2499255251/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-117881/625000000) (117881/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (3637383/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (35476361/2500000000) := imul_nn (3637383/500000000) (35476361/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4358822093/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4415775683/10000000000) := imul_nn (4358822093/10000000000) (4415775683/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1215902471/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19733526451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1833296107/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18588876259/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6 : (1796411/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1814213/1048576) := imul_nn (1796411/1048576) (1814213/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1763/1024) (8901/1048576) (by norm_num) hx6
  have hc6 : (-317407457/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141913887/1000000000) := cos_encl2 _ (1763/1024) (isub (-317407457/2000000000) (-141913887/1000000000) (imul_py (-375778789/2500000000) (-1503060999/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-83922129/10000000000) (83922129/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9873271223/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899146271/10000000000) := sin_encl2 _ (1763/1024) (iadd (9873271223/10000000000) (9899146271/10000000000) (imul_nn (197720613/200000000) (2471596711/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-12759427/10000000000) (12759427/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-159724799/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-7042073/125000000) := imul_px (-159724799/2500000000) (-7042073/125000000) hp6 hc6 (by norm_num)
  have hi6 : (3919464017/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1992567109/5000000000) := imul_nn (3919464017/10000000000) (1992567109/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (940777017/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19170160611/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22252425087/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22574010477/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7 : (1951165/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1970755/1048576) := imul_nn (1951165/1048576) (1970755/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1915/1024) (9795/1048576) (by norm_num) hx7
  have hc7 : (-1518986161/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-714831417/2500000000) := cos_encl2 _ (1915/1024) (isub (-1518986161/5000000000) (-714831417/2500000000) (imul_py (-2948713321/10000000000) (-2948584669/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-89259001/10000000000) (89259001/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9527408147/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9582914321/10000000000) := sin_encl2 _ (1915/1024) (iadd (9527408147/10000000000) (9582914321/10000000000) (imul_nn (4777476393/5000000000) (4777684841/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27544639/10000000000) (27544639/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-565461009/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-52417921/500000000) := imul_px (-565461009/5000000000) (-52417921/500000000) hp7 hc7 (by norm_num)
  have hi7 : (1746589881/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (891839001/2500000000) := imul_nn (1746589881/5000000000) (891839001/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (8842309161/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (18121802191/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25745604849/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26141366481/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2229831129/2500000000) (-8565986999/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (6154808659/2500000000) (25242757009/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-3958227063/5000000000) (-366925447/500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3891727997/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (933826107/1000000000) := iadd (3891727997/5000000000) (933826107/1000000000) (iadd (392497753/250000000) (1667677001/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1691091627/1000000000) (17498865241/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2573290763/2000000000) (-3117631837/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (12226129167/5000000000) (6242873007/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (440995159/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2956530361/5000000000) := isub (440995159/1000000000) (2956530361/5000000000) (isub (14690721809/5000000000) (1897832441/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3891727997/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (440995159/1000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (65/128) (33/64) (309/320) (3122761/8388608) (3891727997/5000000000) (440995159/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (309/320) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (309/320) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (87675/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/131072) := imul_nn (87675/131072) (88581/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1377/2048) (453/131072) (by norm_num) hx2
  have hc2 : (7801946457/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1569009019/2000000000) := cos_encl2 _ (1377/2048) (isub (7801946457/10000000000) (1569009019/2000000000) (imul_nn (7823472413/10000000000) (7823519139/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-5381489/2500000000) (5381489/2500000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1240258047/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6255405411/10000000000) := sin_encl2 _ (1377/2048) (iadd (1240258047/2000000000) (6255405411/10000000000) (imul_nn (6228329223/10000000000) (6228366423/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-6759747/2500000000) (6759747/2500000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (548701407/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2773642947/5000000000) := imul_nn (548701407/1000000000) (2773642947/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4361292013/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4423240629/10000000000) := imul_nn (4361292013/10000000000) (4423240629/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1548701407/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7773642947/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4361292013/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4423240629/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (278053/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280795/262144) := imul_nn (278053/262144) (280795/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2183/2048) (1371/262144) (by norm_num) hx3
  have hc3 : (4791169371/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2441392027/5000000000) := cos_encl2 _ (2183/2048) (isub (4791169371/10000000000) (2441392027/5000000000) (imul_nn (1209235909/2500000000) (4837009789/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-9154853/2000000000) (9154853/2000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8726916173/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8777630513/10000000000) := sin_encl2 _ (2183/2048) (iadd (8726916173/10000000000) (8777630513/10000000000) (imul_nn (8752213493/10000000000) (8752333193/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-632433/250000000) (632433/250000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1371271021/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2819077511/10000000000) := imul_nn (1371271021/5000000000) (2819077511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4995426513/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5067768819/10000000000) := imul_nn (4995426513/10000000000) (5067768819/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1139347257/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3673272681/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4678359263/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1186376181/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (701833/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (708727/524288) := imul_nn (701833/524288) (708727/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2755/2048) (3447/524288) (by norm_num) hx4
  have hc4 : (217260259/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (28760151/125000000) := cos_encl2 _ (2755/2048) (isub (217260259/1000000000) (28760151/125000000) (imul_nn (2236683163/10000000000) (2236731507/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-64080573/10000000000) (64080573/10000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9731725759/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4880673891/5000000000) := sin_encl2 _ (2755/2048) (iadd (9731725759/10000000000) (4880673891/5000000000) (imul_nn (9746431443/10000000000) (4873321049/5000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-3676421/2500000000) (3676421/2500000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1074599409/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (230081263/2000000000) := imul_nn (1074599409/10000000000) (230081263/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4813446693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (976135011/2000000000) := imul_nn (4813446693/10000000000) (976135011/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (19304155521/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (487919243/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14170165219/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14371684503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (407331/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (411357/262144) := imul_nn (407331/262144) (411357/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1599/1024) (2013/262144) (by norm_num) hx5
  have hc5 : (637531/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4237853/250000000) := cos_encl2 _ (1599/1024) (isub (637531/400000000) (4237853/250000000) (imul_nn (9272483/1000000000) (18545513/2000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-15357311/2000000000) (15357311/2000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999281597/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80002257/80000000) := sin_encl2 _ (1599/1024) (iadd (4999281597/5000000000) (80002257/80000000) (imul_nn (624954703/625000000) (9999570071/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-356027/5000000000) (356027/5000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (7038749/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (75809049/10000000000) := imul_nn (7038749/10000000000) (75809049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (551952603/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (223613193/500000000) := imul_nn (551952603/1250000000) (223613193/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1931119427/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19592578769/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18585786043/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18843948363/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (453553/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (458063/262144) := imul_nn (453553/262144) (458063/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3561/2048) (2255/262144) (by norm_num) hx6
  have hc6 : (-1756654969/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-793485829/5000000000) := cos_encl2 _ (3561/2048) (isub (-1756654969/10000000000) (-793485829/5000000000) (imul_py (-835922121/5000000000) (-334356477/2000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-84810727/10000000000) (84810727/10000000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9844510183/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9873637847/10000000000) := sin_encl2 _ (3561/2048) (iadd (9844510183/10000000000) (9873637847/10000000000) (imul_nn (4929445813/5000000000) (2464814101/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-14381443/10000000000) (14381443/10000000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-89643953/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-319436151/5000000000) := imul_px (-89643953/1250000000) (-319436151/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3963136241/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (503862137/1250000000) := imul_nn (3963136241/10000000000) (503862137/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (9297021323/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18953706467/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5637230571/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22874845459/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (985147/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (994757/524288) := imul_nn (985147/524288) (994757/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3867/2048) (4805/524288) (by norm_num) hx7
  have hc7 : (-1603962281/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-94801631/312500000) := cos_encl2 _ (3867/2048) (isub (-1603962281/5000000000) (-94801631/312500000) (imul_py (-3120853911/10000000000) (-3120722843/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-87070651/10000000000) (87070651/10000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9471539529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9529142591/10000000000) := sin_encl2 _ (3867/2048) (iadd (9471539529/10000000000) (9529142591/10000000000) (imul_nn (9500141563/10000000000) (9500540557/10000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-14301017/5000000000) (14301017/5000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-48499279/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-282328223/2500000000) := imul_px (-48499279/400000000) (-282328223/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (881473141/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3601678719/10000000000) := imul_nn (881473141/2500000000) (3601678719/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (17381560671/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (712975743/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (203709491/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13238262089/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1052613/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1062971/524288) := imul_nn (1052613/524288) (1062971/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1033/512) (5179/524288) (by norm_num) hx8
  have hc8 : (-440974007/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2115679227/5000000000) := cos_encl2 _ (1033/512) (isub (-440974007/1000000000) (-2115679227/5000000000) (imul_py (-4320654663/10000000000) (-4320443861/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-89085407/10000000000) (89085407/10000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8975302327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1132637819/1250000000) := sin_encl2 _ (1033/512) (iadd (8975302327/10000000000) (1132637819/1250000000) (imul_nn (9017982439/10000000000) (225460561/250000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-2667507/625000000) (2667507/625000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-97442449/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1471903111/10000000000) := imul_px (-97442449/625000000) (-1471903111/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1561056049/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1601792413/5000000000) := imul_nn (1561056049/5000000000) (1601792413/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (15822481487/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (511015327/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14598463473/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7420027251/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-511015327/625000000) (-3893813803/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14096641291/5000000000) (28938106279/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-97442449/78125000) (-1471903111/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3772201939/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1875050757/2000000000) := iadd (3772201939/5000000000) (1875050757/2000000000) (iadd (400340747/200000000) (21150478673/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3055716737/2000000000) (15943678203/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-7420027251/5000000000) (-14370362481/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1561056049/625000000) (1601792413/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2010133779/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5806835921/10000000000) := isub (2010133779/5000000000) (5806835921/10000000000) (isub (14824473083/5000000000) (6156746541/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3772201939/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2010133779/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (65/128) (39/40) (1482911/4194304) (3772201939/5000000000) (2010133779/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (309/320) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (309/320) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (87675/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/131072) := imul_nn (87675/131072) (88581/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1377/2048) (453/131072) (by norm_num) hx2
  have hc2 : (7801946457/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1569009019/2000000000) := cos_encl2 _ (1377/2048) (isub (7801946457/10000000000) (1569009019/2000000000) (imul_nn (7823472413/10000000000) (7823519139/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-5381489/2500000000) (5381489/2500000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1240258047/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6255405411/10000000000) := sin_encl2 _ (1377/2048) (iadd (1240258047/2000000000) (6255405411/10000000000) (imul_nn (6228329223/10000000000) (6228366423/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-6759747/2500000000) (6759747/2500000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1091476257/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5517327157/10000000000) := imul_nn (1091476257/2000000000) (5517327157/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1084434681/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (549919053/1250000000) := imul_nn (1084434681/2500000000) (549919053/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3091476257/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15517327157/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1084434681/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (549919053/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (278053/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280795/262144) := imul_nn (278053/262144) (280795/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2183/2048) (1371/262144) (by norm_num) hx3
  have hc3 : (4791169371/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2441392027/5000000000) := cos_encl2 _ (2183/2048) (isub (4791169371/10000000000) (2441392027/5000000000) (imul_nn (1209235909/2500000000) (4837009789/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-9154853/2000000000) (9154853/2000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8726916173/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8777630513/10000000000) := sin_encl2 _ (2183/2048) (iadd (8726916173/10000000000) (8777630513/10000000000) (imul_nn (8752213493/10000000000) (8752333193/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-632433/250000000) (632433/250000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1359551841/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2794985209/10000000000) := imul_nn (1359551841/5000000000) (2794985209/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (309545907/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (502445883/1000000000) := imul_nn (309545907/625000000) (502445883/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (18176484967/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9156156183/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2322618309/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4711905627/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (701833/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (708727/524288) := imul_nn (701833/524288) (708727/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2755/2048) (3447/524288) (by norm_num) hx4
  have hc4 : (217260259/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (28760151/125000000) := cos_encl2 _ (2755/2048) (isub (217260259/1000000000) (28760151/125000000) (imul_nn (2236683163/10000000000) (2236731507/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-64080573/10000000000) (64080573/10000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9731725759/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4880673891/5000000000) := sin_encl2 _ (2755/2048) (iadd (9731725759/10000000000) (4880673891/5000000000) (imul_nn (9746431443/10000000000) (4873321049/5000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-3676421/2500000000) (3676421/2500000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1063023783/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (113801429/1000000000) := imul_nn (1063023783/10000000000) (113801429/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4761596063/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4828101067/10000000000) := imul_nn (4761596063/10000000000) (4828101067/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15391607/8000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (151955677/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14052069299/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14251912321/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (407331/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (411357/262144) := imul_nn (407331/262144) (411357/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1599/1024) (2013/262144) (by norm_num) hx5
  have hc5 : (637531/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4237853/250000000) := cos_encl2 _ (1599/1024) (isub (637531/400000000) (4237853/250000000) (imul_nn (9272483/1000000000) (18545513/2000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-15357311/2000000000) (15357311/2000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999281597/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80002257/80000000) := sin_encl2 _ (1599/1024) (iadd (4999281597/5000000000) (80002257/80000000) (imul_nn (624954703/625000000) (9999570071/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-356027/5000000000) (356027/5000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (6950799/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (14972363/2000000000) := imul_nn (6950799/10000000000) (14972363/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4360447369/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4416382929/10000000000) := imul_nn (4360447369/10000000000) (4416382929/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19246459549/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19525188471/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4603129167/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (74673181/40000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6 : (453553/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (458063/262144) := imul_nn (453553/262144) (458063/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3561/2048) (2255/262144) (by norm_num) hx6
  have hc6 : (-1756654969/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-793485829/5000000000) := cos_encl2 _ (3561/2048) (isub (-1756654969/10000000000) (-793485829/5000000000) (imul_py (-835922121/5000000000) (-334356477/2000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-84810727/10000000000) (84810727/10000000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9844510183/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9873637847/10000000000) := sin_encl2 _ (3561/2048) (iadd (9844510183/10000000000) (9873637847/10000000000) (imul_nn (4929445813/5000000000) (2464814101/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-14381443/10000000000) (14381443/10000000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-141436557/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-629991637/10000000000) := imul_px (-141436557/2000000000) (-629991637/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1954023269/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1987432601/5000000000) := imul_nn (1954023269/5000000000) (1987432601/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4634819191/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9447598417/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11160281603/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5660790113/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7 : (985147/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (994757/524288) := imul_nn (985147/524288) (994757/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3867/2048) (4805/524288) (by norm_num) hx7
  have hc7 : (-1603962281/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-94801631/312500000) := cos_encl2 _ (3867/2048) (isub (-1603962281/5000000000) (-94801631/312500000) (imul_py (-3120853911/10000000000) (-3120722843/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-87070651/10000000000) (87070651/10000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9471539529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9529142591/10000000000) := sin_encl2 _ (3867/2048) (iadd (9471539529/10000000000) (9529142591/10000000000) (imul_nn (9500141563/10000000000) (9500540557/10000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-14301017/5000000000) (14301017/5000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-46648/390625) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1112274427/10000000000) := imul_px (-46648/390625) (-1112274427/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1736347897/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1773669413/5000000000) := imul_nn (1736347897/5000000000) (1773669413/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4336271991/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17782922407/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25793259/10000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13095249639/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8752532123/10000000000) (-4200763491/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (24906615721/10000000000) (25535736797/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-326536/390625) (-7785920989/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3897380999/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4674144413/5000000000) := iadd (3897380999/5000000000) (4674144413/5000000000) (iadd (8077041799/5000000000) (3426841963/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3349770113/2000000000) (17338349347/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-3222659091/2500000000) (-3123402457/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (12154435279/5000000000) (12415685891/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4411088611/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5920115153/10000000000) := isub (4411088611/10000000000) (5920115153/10000000000) (isub (29242460393/10000000000) (30228985711/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3897380999/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4411088611/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (65/128) (33/64) (39/40) (3122761/8388608) (3897380999/5000000000) (4411088611/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (153/160) ≤ t) (h4 : t ≤ (309/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/160) ≤ t ∧ t ≤ (309/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (347451/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (350917/524288) := imul_nn (347451/524288) (350917/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (341/512) (1733/524288) (by norm_num) hx2
  have hc2 : (1568486187/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1576663937/2000000000) := cos_encl2 _ (341/512) (isub (1568486187/2000000000) (1576663937/2000000000) (imul_nn (982856729/1250000000) (1965724197/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20422897/10000000000) (20422897/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6152556217/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1551142641/2500000000) := sin_encl2 _ (341/512) (iadd (6152556217/10000000000) (1551142641/2500000000) (imul_nn (6178546513/10000000000) (1544645067/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3248787/1250000000) (3248787/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2713303831/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1378575843/2500000000) := imul_nn (2713303831/5000000000) (1378575843/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2128645377/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4340035131/10000000000) := imul_nn (2128645377/5000000000) (4340035131/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7713303831/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3878575843/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2128645377/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4340035131/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3 : (275377/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (278095/262144) := imul_nn (275377/262144) (278095/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1081/1024) (1359/262144) (by norm_num) hx3
  have hc3 : (4881319223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2485806821/5000000000) := cos_encl2 _ (1081/1024) (isub (4881319223/10000000000) (2485806821/5000000000) (imul_nn (4926433331/10000000000) (2463249767/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11278527/2500000000) (11278527/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (867661893/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8727815529/10000000000) := sin_encl2 _ (1081/1024) (iadd (867661893/1000000000) (8727815529/10000000000) (imul_nn (8702158759/10000000000) (87022757/100000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25539829/10000000000) (25539829/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (544623569/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1410755811/5000000000) := imul_nn (544623569/2000000000) (1410755811/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2420191629/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4953247521/10000000000) := imul_nn (2420191629/5000000000) (4953247521/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18149725507/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9167907497/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2274418503/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2323320663/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4 : (1389805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1403667/1048576) := imul_nn (1389805/1048576) (1403667/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (341/256) (6931/1048576) (by norm_num) hx4
  have hc4 : (92030141/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1214626581/5000000000) := cos_encl2 _ (341/256) (isub (92030141/400000000) (1214626581/5000000000) (imul_nn (236497751/1000000000) (2365029177/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12844797/2000000000) (12844797/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4850231441/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9731940433/10000000000) := sin_encl2 _ (341/256) (iadd (4850231441/5000000000) (9731940433/10000000000) (imul_nn (1214511941/1250000000) (9716307787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7816323/5000000000) (7816323/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1101604213/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1188600011/10000000000) := imul_nn (1101604213/10000000000) (1188600011/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (464459607/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4761704001/10000000000) := imul_nn (464459607/1000000000) (4761704001/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (481283243/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3904883001/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6871135041/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14054986653/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (1613401/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1629607/1048576) := imul_nn (1613401/1048576) (1629607/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3167/2048) (8103/1048576) (by norm_num) hx5
  have hc5 : (166811343/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (80331263/2500000000) := cos_encl2 _ (3167/2048) (isub (166811343/10000000000) (80331263/2500000000) (imul_nn (244064553/10000000000) (122035921/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7725321/1000000000) (7725321/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998967283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (99989071/100000000) := sin_encl2 _ (3167/2048) (iadd (1998967283/2000000000) (99989071/100000000) (imul_nn (9996722511/10000000000) (2499255251/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-117881/625000000) (117881/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (35470523/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (17516541/1250000000) := imul_nn (35470523/5000000000) (17516541/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (265660949/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4360600329/10000000000) := imul_nn (265660949/625000000) (4360600329/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9661135383/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19664547333/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8996422633/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9207793491/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6 : (1796411/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1814213/1048576) := imul_nn (1796411/1048576) (1814213/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1763/1024) (8901/1048576) (by norm_num) hx6
  have hc6 : (-317407457/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141913887/1000000000) := cos_encl2 _ (1763/1024) (isub (-317407457/2000000000) (-141913887/1000000000) (imul_py (-375778789/2500000000) (-1503060999/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-83922129/10000000000) (83922129/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9873271223/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899146271/10000000000) := sin_encl2 _ (1763/1024) (iadd (9873271223/10000000000) (9899146271/10000000000) (imul_nn (197720613/200000000) (2471596711/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-12759427/10000000000) (12759427/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-157504541/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-13695311/250000000) := imul_px (-157504541/2500000000) (-13695311/250000000) hp6 hc6 (by norm_num)
  have hi6 : (3811255487/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3929738773/10000000000) := imul_nn (3811255487/10000000000) (3929738773/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9346126301/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19116734893/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21804100753/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4469065151/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp50 rp51 h1 h2
  have hx7 : (1951165/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1970755/1048576) := imul_nn (1951165/1048576) (1970755/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1915/1024) (9795/1048576) (by norm_num) hx7
  have hc7 : (-1518986161/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-714831417/2500000000) := cos_encl2 _ (1915/1024) (isub (-1518986161/5000000000) (-714831417/2500000000) (imul_py (-2948713321/10000000000) (-2948584669/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-89259001/10000000000) (89259001/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9527408147/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9582914321/10000000000) := sin_encl2 _ (1915/1024) (iadd (9527408147/10000000000) (9582914321/10000000000) (imul_nn (4777476393/5000000000) (4777684841/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27544639/10000000000) (27544639/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1113859289/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-40678513/400000000) := imul_px (-1113859289/10000000000) (-40678513/400000000) hp7 hc7 (by norm_num)
  have hi7 : (3388568157/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3513533699/10000000000) := imul_nn (3388568157/10000000000) (3513533699/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (17578393313/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4524943017/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2519266891/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12929429727/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1095884637/1250000000) (-1647974373/2000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4818097929/2000000000) (24969961161/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-7797015023/10000000000) (-284749591/400000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3763198763/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9611349521/10000000000) := iadd (3763198763/5000000000) (9611349521/10000000000) (iadd (15323412549/10000000000) (1045630581/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3361867721/2000000000) (4369398101/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12525385049/10000000000) (-11809063551/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (23719977099/10000000000) (24594735893/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4023666263/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3141500177/5000000000) := isub (4023666263/10000000000) (3141500177/5000000000) (isub (7154600539/2500000000) (30002977453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3763198763/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4023666263/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (309/320) (6151293/16777216) (3763198763/5000000000) (4023666263/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (309/320) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (309/320) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (87675/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/131072) := imul_nn (87675/131072) (88581/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1377/2048) (453/131072) (by norm_num) hx2
  have hc2 : (7801946457/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1569009019/2000000000) := cos_encl2 _ (1377/2048) (isub (7801946457/10000000000) (1569009019/2000000000) (imul_nn (7823472413/10000000000) (7823519139/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-5381489/2500000000) (5381489/2500000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1240258047/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6255405411/10000000000) := sin_encl2 _ (1377/2048) (iadd (1240258047/2000000000) (6255405411/10000000000) (imul_nn (6228329223/10000000000) (6228366423/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-6759747/2500000000) (6759747/2500000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2699297117/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2743765339/5000000000) := imul_nn (2699297117/5000000000) (2743765339/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4291012491/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4375593599/10000000000) := imul_nn (4291012491/10000000000) (4375593599/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7699297117/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7743765339/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4291012491/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4375593599/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3 : (278053/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280795/262144) := imul_nn (278053/262144) (280795/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2183/2048) (1371/262144) (by norm_num) hx3
  have hc3 : (4791169371/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2441392027/5000000000) := cos_encl2 _ (2183/2048) (isub (4791169371/10000000000) (2441392027/5000000000) (imul_nn (1209235909/2500000000) (4837009789/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-9154853/2000000000) (9154853/2000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8726916173/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8777630513/10000000000) := sin_encl2 _ (2183/2048) (iadd (8726916173/10000000000) (8777630513/10000000000) (imul_nn (8752213493/10000000000) (8752333193/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-632433/250000000) (632433/250000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (534565277/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2771098671/10000000000) := imul_nn (534565277/2000000000) (2771098671/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4868442337/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (996303747/2000000000) := imul_nn (4868442337/10000000000) (996303747/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (18071420619/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18258629349/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2289863707/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4678556167/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4 : (701833/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (708727/524288) := imul_nn (701833/524288) (708727/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2755/2048) (3447/524288) (by norm_num) hx4
  have hc4 : (217260259/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (28760151/125000000) := cos_encl2 _ (2755/2048) (isub (217260259/1000000000) (28760151/125000000) (imul_nn (2236683163/10000000000) (2236731507/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-64080573/10000000000) (64080573/10000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9731725759/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4880673891/5000000000) := sin_encl2 _ (2755/2048) (iadd (9731725759/10000000000) (4880673891/5000000000) (imul_nn (9746431443/10000000000) (4873321049/5000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-3676421/2500000000) (3676421/2500000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (520122677/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (281438891/2500000000) := imul_nn (520122677/5000000000) (281438891/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2329782391/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (477609261/1000000000) := imul_nn (2329782391/5000000000) (477609261/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (19111665973/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19384384913/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1381901961/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (883325309/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (407331/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (411357/262144) := imul_nn (407331/262144) (411357/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1599/1024) (2013/262144) (by norm_num) hx5
  have hc5 : (637531/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4237853/250000000) := cos_encl2 _ (1599/1024) (isub (637531/400000000) (4237853/250000000) (imul_nn (9272483/1000000000) (18545513/2000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-15357311/2000000000) (15357311/2000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999281597/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80002257/80000000) := sin_encl2 _ (1599/1024) (iadd (4999281597/5000000000) (80002257/80000000) (imul_nn (624954703/625000000) (9999570071/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-356027/5000000000) (356027/5000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (6778183/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (73926413/10000000000) := imul_nn (6778183/10000000000) (73926413/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2126080049/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1090299997/2500000000) := imul_nn (2126080049/5000000000) (1090299997/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4779611039/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9729155663/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4517794927/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4623601233/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6 : (453553/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (458063/262144) := imul_nn (453553/262144) (458063/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3561/2048) (2255/262144) (by norm_num) hx6
  have hc6 : (-1756654969/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-793485829/5000000000) := cos_encl2 _ (3561/2048) (isub (-1756654969/10000000000) (-793485829/5000000000) (imul_py (-835922121/5000000000) (-334356477/2000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-84810727/10000000000) (84810727/10000000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9844510183/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9873637847/10000000000) := sin_encl2 _ (3561/2048) (iadd (9844510183/10000000000) (9873637847/10000000000) (imul_nn (4929445813/5000000000) (2464814101/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-14381443/10000000000) (14381443/10000000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-27894103/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-306299417/5000000000) := imul_px (-27894103/400000000) (-306299417/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1900076611/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1959806251/5000000000) := imul_nn (1900076611/5000000000) (1959806251/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (18421091581/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4711428123/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2187133293/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11207008717/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp50 rp51 h1 h2
  have hx7 : (985147/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (994757/524288) := imul_nn (985147/524288) (994757/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3867/2048) (4805/524288) (by norm_num) hx7
  have hc7 : (-1603962281/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-94801631/312500000) := cos_encl2 _ (3867/2048) (isub (-1603962281/5000000000) (-94801631/312500000) (imul_py (-3120853911/10000000000) (-3120722843/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-87070651/10000000000) (87070651/10000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9471539529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9529142591/10000000000) := sin_encl2 _ (3867/2048) (iadd (9471539529/10000000000) (9529142591/10000000000) (imul_nn (9500141563/10000000000) (9500540557/10000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-14301017/5000000000) (14301017/5000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-73510721/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-215792943/2000000000) := imul_px (-73510721/625000000) (-215792943/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (336869763/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3493818529/10000000000) := imul_nn (336869763/1000000000) (3493818529/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3448984009/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17766747777/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (157750191/62500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25907835963/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8 : (1052613/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1062971/524288) := imul_nn (1052613/524288) (1062971/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1033/512) (5179/524288) (by norm_num) hx8
  have hc8 : (-440974007/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2115679227/5000000000) := cos_encl2 _ (1033/512) (isub (-440974007/1000000000) (-2115679227/5000000000) (imul_py (-4320654663/10000000000) (-4320443861/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-89085407/10000000000) (89085407/10000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8975302327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1132637819/1250000000) := sin_encl2 _ (1033/512) (iadd (8975302327/10000000000) (1132637819/1250000000) (imul_nn (9017982439/10000000000) (225460561/250000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-2667507/625000000) (2667507/625000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-150923691/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-175235903/1250000000) := imul_px (-150923691/1000000000) (-175235903/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1486799311/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (124046771/400000000) := imul_nn (1486799311/5000000000) (124046771/400000000) hp8 hs8 (by norm_num)
  have hS8 : (3147136627/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (16364860553/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14106814591/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14504502619/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-7926729331/10000000000) (-7376101469/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (13621892839/5000000000) (7070945027/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-150923691/125000000) (-175235903/156250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7243161067/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9692580847/10000000000) := iadd (7243161067/10000000000) (9692580847/10000000000) (iadd (19317056347/10000000000) (20907678639/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15194769027/10000000000) (99723369/62500000) hT hS8 (by norm_num)
  have f2 := imul_py (-14051236913/10000000000) (-13225138679/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1486799311/625000000) (124046771/50000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (1805276753/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6218186977/10000000000) := isub (1805276753/5000000000) (6218186977/10000000000) (isub (14209953853/5000000000) (30006975953/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7243161067/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1805276753/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (33/64) (17/32) (39/40) (5742015/16777216) (7243161067/10000000000) (1805276753/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (153/160) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (309/320) with g2 | g2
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
    rcases le_total t (309/320) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (153/160) ≤ |s.im| → |s.im| ≤ (39/40) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c21
end EM

#print axioms EM.RB_T120_c21.zeta_ne_zero_rect
