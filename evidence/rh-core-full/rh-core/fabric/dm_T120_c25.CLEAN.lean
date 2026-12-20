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

namespace RB_T120_c25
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

theorem pt0 : ((192509673/250000000) ≤ Real.cos (1417/2048) ∧ Real.cos (1417/2048) ≤ (7700386921/10000000000)) ∧ ((3189985943/5000000000) ≤ Real.sin (1417/2048) ∧ Real.sin (1417/2048) ≤ (6379971887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((182621081/400000000) ≤ Real.cos (1123/1024) ∧ Real.cos (1123/1024) ≤ (2282763513/5000000000)) ∧ ((4448481847/5000000000) ≤ Real.sin (1123/1024) ∧ Real.sin (1123/1024) ≤ (1779392739/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((927196921/5000000000) ≤ Real.cos (2835/2048) ∧ Real.cos (2835/2048) ≤ (1854393843/10000000000)) ∧ ((9826557051/10000000000) ≤ Real.sin (2835/2048) ∧ Real.sin (2835/2048) ≤ (2456639263/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-180647011/5000000000) ≤ Real.cos (3291/2048) ∧ Real.cos (3291/2048) ≤ (-361294021/10000000000)) ∧ ((12491839/12500000) ≤ Real.sin (3291/2048) ∧ Real.sin (3291/2048) ≤ (9993471201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-541343147/2500000000) ≤ Real.cos (229/128) ∧ Real.cos (229/128) ≤ (-2165372587/10000000000)) ∧ ((4881371773/5000000000) ≤ Real.sin (229/128) ∧ Real.sin (229/128) ≤ (9762743547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3635490143/10000000000) ≤ Real.cos (3979/2048) ∧ Real.cos (3979/2048) ≤ (-1817745071/5000000000)) ∧ ((9315750717/10000000000) ≤ Real.sin (3979/2048) ∧ Real.sin (3979/2048) ≤ (4657875359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-968272153/2000000000) ≤ Real.cos (1063/512) ∧ Real.cos (1063/512) ≤ (-1210340191/2500000000)) ∧ ((2187481799/2500000000) ≤ Real.sin (1063/512) ∧ Real.sin (1063/512) ≤ (8749927197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-5835158631/10000000000) ≤ Real.cos (4493/2048) ∧ Real.cos (4493/2048) ≤ (-583515863/1000000000)) ∧ ((126890897/156250000) ≤ Real.sin (4493/2048) ∧ Real.sin (4493/2048) ≤ (8121017409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-6654016907/10000000000) ≤ Real.cos (1177/512) ∧ Real.cos (1177/512) ≤ (-3327008453/5000000000)) ∧ ((7464854921/10000000000) ≤ Real.sin (1177/512) ∧ Real.sin (1177/512) ≤ (3732427461/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-8361569981/10000000000) ≤ Real.cos (5245/2048) ∧ Real.cos (5245/2048) ≤ (-418078499/500000000)) ∧ ((5484901773/10000000000) ≤ Real.sin (5245/2048) ∧ Real.sin (5245/2048) ≤ (2742450887/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-8742890843/10000000000) ≤ Real.cos (1349/512) ∧ Real.cos (1349/512) ≤ (-4371445421/5000000000)) ∧ ((4854056007/10000000000) ≤ Real.sin (1349/512) ∧ Real.sin (1349/512) ≤ (606757001/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((1123970219/2500000000) ≤ Real.cos (1131/1024) ∧ Real.cos (1131/1024) ≤ (4495880877/10000000000)) ∧ ((4466179999/5000000000) ≤ Real.sin (1131/1024) ∧ Real.sin (1131/1024) ≤ (8932359999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((219793059/1250000000) ≤ Real.cos (2855/2048) ∧ Real.cos (2855/2048) ≤ (1758344473/10000000000)) ∧ ((1968839503/2000000000) ≤ Real.sin (2855/2048) ∧ Real.sin (2855/2048) ≤ (2461049379/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-572283961/2500000000) ≤ Real.cos (1845/1024) ∧ Real.cos (1845/1024) ≤ (-2289135843/10000000000)) ∧ ((4867233739/5000000000) ≤ Real.sin (1845/1024) ∧ Real.sin (1845/1024) ≤ (9734467479/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-74516651/125000000) ≤ Real.cos (4525/2048) ∧ Real.cos (4525/2048) ≤ (-5961332079/10000000000)) ∧ ((8028855449/10000000000) ≤ Real.sin (4525/2048) ∧ Real.sin (4525/2048) ≤ (160577109/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((7647163489/10000000000) ≤ Real.cos (717/1024) ∧ Real.cos (717/1024) ≤ (764716349/1000000000)) ∧ ((6443670581/10000000000) ≤ Real.sin (717/1024) ∧ Real.sin (717/1024) ≤ (3221835291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4447839713/10000000000) ≤ Real.cos (2273/2048) ∧ Real.cos (2273/2048) ≤ (2223919857/5000000000)) ∧ ((8956378837/10000000000) ≤ Real.sin (2273/2048) ∧ Real.sin (2273/2048) ≤ (4478189419/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((847910943/5000000000) ≤ Real.cos (717/512) ∧ Real.cos (717/512) ≤ (1695821887/10000000000)) ∧ ((4927580241/5000000000) ≤ Real.sin (717/512) ∧ Real.sin (717/512) ≤ (9855160483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-275761187/5000000000) ≤ Real.cos (1665/1024) ∧ Real.cos (1665/1024) ≤ (-551522373/10000000000)) ∧ ((998477957/1000000000) ≤ Real.sin (1665/1024) ∧ Real.sin (1665/1024) ≤ (9984779571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-2369859737/10000000000) ≤ Real.cos (3707/2048) ∧ Real.cos (3707/2048) ≤ (-296232467/1250000000)) ∧ ((1943026143/2000000000) ≤ Real.sin (3707/2048) ∧ Real.sin (3707/2048) ≤ (2428782679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-153932131/400000000) ≤ Real.cos (2013/1024) ∧ Real.cos (2013/1024) ≤ (-1924151637/5000000000)) ∧ ((4614936671/5000000000) ≤ Real.sin (2013/1024) ∧ Real.sin (2013/1024) ≤ (9229873343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-755418047/1250000000) ≤ Real.cos (2273/1024) ∧ Real.cos (2273/1024) ≤ (-9669351/16000000)) ∧ ((7967307497/10000000000) ≤ Real.sin (2273/1024) ∧ Real.sin (2273/1024) ≤ (3983653749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((7656594251/10000000000) ≤ Real.cos (1431/2048) ∧ Real.cos (1431/2048) ≤ (1914148563/2500000000)) ∧ ((1608115443/2500000000) ≤ Real.sin (1431/2048) ∧ Real.sin (1431/2048) ≤ (6432461773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((893938519/2000000000) ≤ Real.cos (567/512) ∧ Real.cos (567/512) ≤ (1117423149/2500000000)) ∧ ((2236373293/2500000000) ≤ Real.sin (567/512) ∧ Real.sin (567/512) ≤ (8945493173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((345899309/2000000000) ≤ Real.cos (2861/2048) ∧ Real.cos (2861/2048) ≤ (864748273/5000000000)) ∧ ((492465333/500000000) ≤ Real.sin (2861/2048) ∧ Real.sin (2861/2048) ≤ (9849306661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-25625761/500000000) ≤ Real.cos (1661/1024) ∧ Real.cos (1661/1024) ≤ (-512515219/10000000000)) ∧ ((9986857771/10000000000) ≤ Real.sin (1661/1024) ∧ Real.sin (1661/1024) ≤ (2496714443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-1163571773/5000000000) ≤ Real.cos (1849/1024) ∧ Real.cos (1849/1024) ≤ (-465428709/2000000000)) ∧ ((303920353/312500000) ≤ Real.sin (1849/1024) ∧ Real.sin (1849/1024) ≤ (9725451297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1901594919/5000000000) ≤ Real.cos (251/128) ∧ Real.cos (251/128) ≤ (-3803189837/10000000000)) ∧ ((4624276891/5000000000) ≤ Real.sin (251/128) ∧ Real.sin (251/128) ≤ (9248553783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-46878627/78125000) ≤ Real.cos (4535/2048) ∧ Real.cos (4535/2048) ≤ (-1200092851/2000000000)) ∧ ((7999651787/10000000000) ≤ Real.sin (4535/2048) ∧ Real.sin (4535/2048) ≤ (1999912947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-6816420193/10000000000) ≤ Real.cos (4753/2048) ∧ Real.cos (4753/2048) ≤ (-213013131/312500000)) ∧ ((292674333/400000000) ≤ Real.sin (4753/2048) ∧ Real.sin (4753/2048) ≤ (3658429163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (159/160) ≤ t) (h4 : t ≤ (321/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/160) ≤ t ∧ t ≤ (321/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (721919/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (729089/1048576) := imul_nn (721919/1048576) (729089/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1417/2048) (3585/1048576) (by norm_num) hx2
  have hc2 : (1535705857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (154443991/200000000) := cos_encl2 _ (1417/2048) (isub (1535705857/2000000000) (154443991/200000000) (imul_nn (3850170957/5000000000) (7700386921/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21812629/10000000000) (21812629/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1588401893/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6406298913/10000000000) := sin_encl2 _ (1417/2048) (iadd (1588401893/2500000000) (6406298913/10000000000) (imul_nn (3189967299/5000000000) (6379971887/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13163513/5000000000) (13163513/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2700108137/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1092084191/2000000000) := imul_nn (2700108137/5000000000) (1092084191/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (139637967/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (566242309/1250000000) := imul_nn (139637967/312500000) (566242309/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7700108137/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3092084191/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (139637967/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (566242309/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1144325/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1155579/1048576) := imul_nn (1144325/1048576) (1155579/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1123/1024) (5627/1048576) (by norm_num) hx3
  have hc3 : (1129429321/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4613271029/10000000000) := cos_encl2 _ (1123/1024) (isub (1129429321/2500000000) (4613271029/10000000000) (imul_nn (4565461287/10000000000) (2282763513/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47744003/10000000000) (47744003/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1774467097/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8921463799/10000000000) := sin_encl2 _ (1123/1024) (iadd (1774467097/2000000000) (8921463799/10000000000) (imul_nn (8896835589/10000000000) (1779392739/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-3062513/1250000000) (3062513/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (258601369/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (20808391/78125000) := imul_nn (258601369/1000000000) (20808391/78125000) hp3 hc3 (by norm_num)
  have hi3 : (1015733371/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5150811029/10000000000) := imul_nn (1015733371/2000000000) (5150811029/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4496557491/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18123895003/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9547081799/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9680749501/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1444549/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1458491/1048576) := imul_nn (1444549/1048576) (1458491/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2835/2048) (6971/1048576) (by norm_num) hx4
  have hc4 : (357805057/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (95986071/500000000) := cos_encl2 _ (2835/2048) (isub (357805057/2000000000) (95986071/500000000) (imul_nn (927176431/5000000000) (1854393843/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65327577/10000000000) (65327577/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9814011771/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9838885181/10000000000) := sin_encl2 _ (2835/2048) (iadd (9814011771/10000000000) (9838885181/10000000000) (imul_nn (98263399/100000000) (2456639263/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12328129/10000000000) (12328129/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (221219187/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (959860939/10000000000) := imul_nn (221219187/2500000000) (959860939/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2427073249/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1229860941/2500000000) := imul_nn (2427073249/5000000000) (1229860941/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2358888339/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9541877971/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14401228297/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2920038653/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (838535/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (846457/524288) := imul_nn (838535/524288) (846457/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3291/2048) (3961/524288) (by norm_num) hx5
  have hc5 : (-436794777/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-57156591/2000000000) := cos_encl2 _ (3291/2048) (isub (-436794777/10000000000) (-57156591/2000000000) (imul_py (-180647011/5000000000) (-36128371/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-15100151/2000000000) (15100151/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998091283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9996200781/10000000000) := sin_encl2 _ (3291/2048) (iadd (1998091283/2000000000) (9996200781/10000000000) (imul_nn (1998637199/2000000000) (9993471201/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-136479/500000000) (136479/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-195340639/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2524181/200000000) := imul_px (-195340639/10000000000) (-2524181/200000000) hp5 hc5 (by norm_num)
  have hi5 : (551505083/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4470438627/10000000000) := imul_nn (551505083/1250000000) (4470438627/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18675766073/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4739386723/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18813268961/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4767657973/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1867053/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1884883/1048576) := imul_nn (1867053/1048576) (1884883/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (229/128) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1124187749/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-416458283/2000000000) := cos_encl2 _ (229/128) (isub (-1124187749/5000000000) (-416458283/2000000000) (imul_py (-541343147/2500000000) (-86611773/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-8300291/1000000000) (8300291/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (608998793/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9781153559/10000000000) := sin_encl2 _ (229/128) (iadd (608998793/625000000) (9781153559/10000000000) (imul_nn (97623907/100000000) (9762743547/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4602503/2500000000) (4602503/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-183579151/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-104784347/1250000000) := imul_px (-183579151/2000000000) (-104784347/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3922665757/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3993140531/10000000000) := imul_nn (3922665757/10000000000) (3993140531/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8878935159/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4529818029/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11367967359/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23063772423/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2027681/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2046815/1048576) := imul_nn (2027681/1048576) (2046815/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3979/2048) (9567/1048576) (by norm_num) hx7
  have hc7 : (-372048521/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3550343759/10000000000) := cos_encl2 _ (3979/2048) (isub (-372048521/1000000000) (-3550343759/10000000000) (imul_py (-3635490143/10000000000) (-1817669413/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-84995067/10000000000) (84995067/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2320548371/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9348920211/10000000000) := sin_encl2 _ (3979/2048) (iadd (2320548371/2500000000) (9348920211/10000000000) (imul_nn (9315362977/10000000000) (4657875359/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-33169493/10000000000) (33169493/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-351552941/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1321657437/10000000000) := imul_px (-351552941/2500000000) (-1321657437/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (172770313/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (883390259/2500000000) := imul_nn (172770313/500000000) (883390259/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (8175829277/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16797614679/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13095670489/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26597333459/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2166781/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2187267/1048576) := imul_nn (2166781/1048576) (2187267/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1063/512) (10243/1048576) (by norm_num) hx8
  have hc8 : (-4926834307/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-594457029/1250000000) := cos_encl2 _ (1063/512) (isub (-4926834307/10000000000) (-594457029/1250000000) (imul_py (-968272153/2000000000) (-2420564887/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-42736771/5000000000) (42736771/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8702216957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4398609981/5000000000) := sin_encl2 _ (1063/512) (iadd (8702216957/10000000000) (4398609981/5000000000) (imul_nn (4374754861/5000000000) (8749927197/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9458553/2000000000) (9458553/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1741899679/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1033927/6250000) := imul_px (-1741899679/10000000000) (-1033927/6250000) hp8 hc8 (by norm_num)
  have hi8 : (1513558867/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (777572051/2500000000) := imul_nn (1513558867/5000000000) (777572051/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (116878071/80000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15143331479/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3652307339/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29707621663/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2289557/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2311275/1048576) := imul_nn (2289557/1048576) (2311275/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4493/2048) (10859/1048576) (by norm_num) hx9
  have hc9 : (-5919259477/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2875372443/5000000000) := cos_encl2 _ (4493/2048) (isub (-5919259477/10000000000) (-2875372443/5000000000) (imul_py (-5835158631/10000000000) (-1458711433/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-42050423/5000000000) (42050423/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (8060153327/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8181446017/10000000000) := sin_encl2 _ (4493/2048) (iadd (8060153327/10000000000) (8181446017/10000000000) (imul_nn (1624116387/2000000000) (8121017409/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-944197/156250000) (944197/156250000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-986543717/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1884289551/10000000000) := imul_px (-986543717/5000000000) (-1884289551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1320495257/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2727149973/10000000000) := imul_nn (1320495257/5000000000) (2727149973/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (12636671441/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1657380241/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15929724613/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8108692909/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2399011/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2421981/1048576) := imul_nn (2399011/1048576) (2421981/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1177/512) (11485/1048576) (by norm_num) hx10
  have hc10 : (-6735779087/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3285927797/5000000000) := cos_encl2 _ (1177/512) (isub (-6735779087/10000000000) (-3285927797/5000000000) (imul_py (-6654016907/10000000000) (-3326808887/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4088109/500000000) (4088109/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (184788151/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3768868017/5000000000) := sin_encl2 _ (1177/512) (iadd (184788151/250000000) (3768868017/5000000000) (imul_nn (466525447/625000000) (3732427461/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-9110139/1250000000) (9110139/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2130041363/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1020575821/5000000000) := imul_px (-2130041363/10000000000) (-1020575821/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2295732963/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (476728507/2000000000) := imul_nn (2295732963/10000000000) (476728507/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5253315039/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5608945143/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34155182189/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34818414171/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2498439/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2522233/1048576) := imul_nn (2498439/1048576) (2522233/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (4903/2048) (11897/1048576) (by norm_num) hx11
  have hc11 : (-7410703159/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7255962829/10000000000) := cos_encl2 _ (4903/2048) (isub (-7410703159/10000000000) (-7255962829/10000000000) (imul_py (-1466713801/2000000000) (-7333096983/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-38567077/5000000000) (38567077/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3357397611/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (430102759/625000000) := sin_encl2 _ (4903/2048) (iadd (3357397611/5000000000) (430102759/625000000) (imul_nn (3399000447/5000000000) (849804809/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10400709/1250000000) (10400709/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1117205989/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-214715089/1000000000) := imul_px (-1117205989/5000000000) (-214715089/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (49675277/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1037447309/5000000000) := imul_nn (49675277/250000000) (1037447309/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (82722181/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2267684849/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (36142193269/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36893308789/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2589187/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2613757/1048576) := imul_nn (2589187/1048576) (2613757/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5081/2048) (12285/1048576) (by norm_num) hx12
  have hc12 : (-7967914517/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7823590793/10000000000) := cos_encl2 _ (5081/2048) (isub (-7967914517/10000000000) (-7823590793/10000000000) (imul_py (-1974005903/2500000000) (-3947740849/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14378181/2000000000) (14378181/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3021629289/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (389293599/625000000) := sin_encl2 _ (5081/2048) (iadd (3021629289/5000000000) (389293599/625000000) (imul_nn (3067883757/5000000000) (767023581/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11563617/1250000000) (11563617/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-115007009/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-55376327/250000000) := imul_px (-115007009/500000000) (-55376327/250000000) hp12 hc12 (by norm_num)
  have hi12 : (1710996763/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (359614239/2000000000) := imul_nn (1710996763/10000000000) (359614239/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (37325487/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1713921579/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2365824377/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2418211249/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1336367/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1349073/524288) := imul_nn (1336367/524288) (1349073/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5245/2048) (6353/524288) (by norm_num) hx13
  have hc13 : (-8428032653/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4147246719/5000000000) := cos_encl2 _ (5245/2048) (isub (-8428032653/10000000000) (-4147246719/5000000000) (imul_py (-8361569981/10000000000) (-836095611/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-4153917/625000000) (4153917/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2691589363/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (87284721/156250000) := sin_encl2 _ (5245/2048) (iadd (2691589363/5000000000) (87284721/156250000) (imul_nn (685562387/1250000000) (2742450887/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10132037/1000000000) (10132037/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1168758469/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2254837687/10000000000) := imul_px (-1168758469/5000000000) (-2254837687/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (731701963/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1549340091/10000000000) := imul_nn (731701963/5000000000) (1549340091/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1817280491/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4600848629/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (19658296979/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1609628803/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (687401/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (693975/262144) := imul_nn (687401/262144) (693975/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1349/512) (3287/262144) (by norm_num) hx14
  have hc14 : (-4401877707/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8681338973/10000000000) := cos_encl2 _ (1349/512) (isub (-4401877707/5000000000) (-8681338973/10000000000) (imul_py (-8742890843/10000000000) (-1092775443/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-60864571/10000000000) (60864571/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2372024049/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4963682329/10000000000) := sin_encl2 _ (1349/512) (iadd (2372024049/5000000000) (4963682329/10000000000) (imul_nn (4853674419/10000000000) (606757001/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-109626321/10000000000) (109626321/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1176451937/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2272837077/10000000000) := imul_px (-1176451937/5000000000) (-2272837077/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (310506491/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1326600619/10000000000) := imul_nn (310506491/2500000000) (1326600619/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (320414277/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (72750361/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (20279309961/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (20783660347/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-72750361/625000000) (-630815607/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (40305128547/10000000000) (10424304643/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (-8235163559/2500000000) (-15909859539/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1240093707/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (9246683887/10000000000) := iadd (1240093707/2000000000) (9246683887/10000000000) (iadd (39141122771/10000000000) (8213280593/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1273646751/10000000000) (2335286589/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-20783660347/10000000000) (-9981222871/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (2173545437/1250000000) (9286204333/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2663683827/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (71632293/125000000) := isub (2663683827/10000000000) (71632293/125000000) (isub (21236092493/10000000000) (2889868367/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1240093707/2000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2663683827/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (65/128) (321/320) (2241951/8388608) (1240093707/2000000000) (2663683827/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (159/160) ≤ t) (h4 : t ≤ (321/320)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/160) ≤ t ∧ t ≤ (321/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (721919/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (729089/1048576) := imul_nn (721919/1048576) (729089/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1417/2048) (3585/1048576) (by norm_num) hx2
  have hc2 : (1535705857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (154443991/200000000) := cos_encl2 _ (1417/2048) (isub (1535705857/2000000000) (154443991/200000000) (imul_nn (3850170957/5000000000) (7700386921/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21812629/10000000000) (21812629/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1588401893/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6406298913/10000000000) := sin_encl2 _ (1417/2048) (iadd (1588401893/2500000000) (6406298913/10000000000) (imul_nn (3189967299/5000000000) (6379971887/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13163513/5000000000) (13163513/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5371052243/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5430931343/10000000000) := imul_nn (5371052243/10000000000) (5430931343/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (888856627/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2252737017/5000000000) := imul_nn (888856627/2000000000) (2252737017/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15371052243/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15430931343/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (888856627/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2252737017/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1144325/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1155579/1048576) := imul_nn (1144325/1048576) (1155579/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1123/1024) (5627/1048576) (by norm_num) hx3
  have hc3 : (1129429321/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4613271029/10000000000) := cos_encl2 _ (1123/1024) (isub (1129429321/2500000000) (4613271029/10000000000) (imul_nn (4565461287/10000000000) (2282763513/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47744003/10000000000) (47744003/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1774467097/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8921463799/10000000000) := sin_encl2 _ (1123/1024) (iadd (1774467097/2000000000) (8921463799/10000000000) (imul_nn (8896835589/10000000000) (1779392739/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-3062513/1250000000) (3062513/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (512782611/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2640711559/10000000000) := imul_nn (512782611/2000000000) (2640711559/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (629407933/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1276697837/2500000000) := imul_nn (629407933/1250000000) (1276697837/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8967482649/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9035821451/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9479546599/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4806132691/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1444549/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1458491/1048576) := imul_nn (1444549/1048576) (1458491/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2835/2048) (6971/1048576) (by norm_num) hx4
  have hc4 : (357805057/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (95986071/500000000) := cos_encl2 _ (2835/2048) (isub (357805057/2000000000) (95986071/500000000) (imul_nn (927176431/5000000000) (1854393843/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65327577/10000000000) (65327577/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9814011771/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9838885181/10000000000) := sin_encl2 _ (2835/2048) (iadd (9814011771/10000000000) (9838885181/10000000000) (imul_nn (98263399/100000000) (2456639263/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12328129/10000000000) (12328129/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (437672411/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (237380361/2500000000) := imul_nn (437672411/5000000000) (237380361/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4801857447/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (973290433/2000000000) := imul_nn (4801857447/10000000000) (973290433/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (470257753/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9510582173/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7140702023/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14478717547/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (838535/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (846457/524288) := imul_nn (838535/524288) (846457/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3291/2048) (3961/524288) (by norm_num) hx5
  have hc5 : (-436794777/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-57156591/2000000000) := cos_encl2 _ (3291/2048) (isub (-436794777/10000000000) (-57156591/2000000000) (imul_py (-180647011/5000000000) (-36128371/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-15100151/2000000000) (15100151/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998091283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9996200781/10000000000) := sin_encl2 _ (3291/2048) (iadd (1998091283/2000000000) (9996200781/10000000000) (imul_nn (1998637199/2000000000) (9993471201/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-136479/500000000) (136479/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-96449929/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-6231603/500000000) := imul_px (-96449929/5000000000) (-6231603/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2178455971/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2207290251/5000000000) := imul_nn (2178455971/5000000000) (2207290251/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9308705131/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9448266143/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4659578997/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18893298049/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (1867053/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1884883/1048576) := imul_nn (1867053/1048576) (1884883/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (229/128) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1124187749/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-416458283/2000000000) := cos_encl2 _ (229/128) (isub (-1124187749/5000000000) (-416458283/2000000000) (imul_py (-541343147/2500000000) (-86611773/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-8300291/1000000000) (8300291/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (608998793/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9781153559/10000000000) := sin_encl2 _ (229/128) (iadd (608998793/625000000) (9781153559/10000000000) (imul_nn (97623907/100000000) (9762743547/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4602503/2500000000) (4602503/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-226284113/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-82662231/1000000000) := imul_px (-226284113/2500000000) (-82662231/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (483517327/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (984408369/2500000000) := imul_nn (483517327/1250000000) (984408369/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1771227381/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2258738747/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5626613651/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (913237261/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (2027681/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2046815/1048576) := imul_nn (2027681/1048576) (2046815/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3979/2048) (9567/1048576) (by norm_num) hx7
  have hc7 : (-372048521/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3550343759/10000000000) := cos_encl2 _ (3979/2048) (isub (-372048521/1000000000) (-3550343759/10000000000) (imul_py (-3635490143/10000000000) (-1817669413/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-84995067/10000000000) (84995067/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2320548371/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9348920211/10000000000) := sin_encl2 _ (3979/2048) (iadd (2320548371/2500000000) (9348920211/10000000000) (imul_nn (9315362977/10000000000) (4657875359/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-33169493/10000000000) (33169493/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1384995713/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-65085849/500000000) := imul_px (-1384995713/10000000000) (-65085849/500000000) hp7 hc7 (by norm_num)
  have hi7 : (68065459/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (174012443/500000000) := imul_nn (68065459/200000000) (174012443/500000000) hp7 hs7 (by norm_num)
  have hS7 : (16327278097/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4192048249/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12954863777/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5262236077/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (2166781/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2187267/1048576) := imul_nn (2166781/1048576) (2187267/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1063/512) (10243/1048576) (by norm_num) hx8
  have hc8 : (-4926834307/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-594457029/1250000000) := cos_encl2 _ (1063/512) (isub (-4926834307/10000000000) (-594457029/1250000000) (imul_py (-968272153/2000000000) (-2420564887/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-42736771/5000000000) (42736771/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8702216957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4398609981/5000000000) := sin_encl2 _ (1063/512) (iadd (8702216957/10000000000) (4398609981/5000000000) (imul_nn (4374754861/5000000000) (8749927197/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9458553/2000000000) (9458553/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1713829977/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1627625563/10000000000) := imul_px (-1713829977/10000000000) (-1627625563/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2978337811/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (612033543/2000000000) := imul_nn (2978337811/10000000000) (612033543/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (365336203/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15140567433/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5777613073/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (293713481/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2289557/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2311275/1048576) := imul_nn (2289557/1048576) (2311275/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4493/2048) (10859/1048576) (by norm_num) hx9
  have hc9 : (-5919259477/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2875372443/5000000000) := cos_encl2 _ (4493/2048) (isub (-5919259477/10000000000) (-2875372443/5000000000) (imul_py (-5835158631/10000000000) (-1458711433/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-42050423/5000000000) (42050423/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (8060153327/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8181446017/10000000000) := sin_encl2 _ (4493/2048) (iadd (8060153327/10000000000) (8181446017/10000000000) (imul_nn (1624116387/2000000000) (8121017409/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-944197/156250000) (944197/156250000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1939506821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1852220229/10000000000) := imul_px (-1939506821/10000000000) (-1852220229/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1298021329/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1340367863/5000000000) := imul_nn (1298021329/5000000000) (1340367863/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (12673941299/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3322086801/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31484108023/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16026041913/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-654035839/1000000000) (-1534735079/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31287332347/10000000000) (8038061647/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-17455561389/10000000000) (-16669982061/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (911426571/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9343324211/10000000000) := iadd (911426571/1250000000) (9343324211/10000000000) (iadd (24746973957/10000000000) (812915821/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2518945833/2000000000) (1332987329/1000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-15775635009/10000000000) (-15250114823/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (11682191961/5000000000) (12063310767/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1859111227/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5741124377/10000000000) := isub (1859111227/5000000000) (5741124377/10000000000) (isub (6961210997/2500000000) (29105508299/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (911426571/1250000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1859111227/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (65/128) (33/64) (321/320) (5497229/16777216) (911426571/1250000000) (1859111227/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (321/320) ≤ t) (h4 : t ≤ (129/128)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (321/320) ≤ t ∧ t ≤ (129/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (45547/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (45781/65536) := imul_nn (45547/65536) (45781/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1427/2048) (117/65536) (by norm_num) hx2
  have hc2 : (1914418451/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7680600059/10000000000) := cos_encl2 _ (1427/2048) (isub (1914418451/2500000000) (7680600059/10000000000) (imul_nn (383456541/500000000) (7669143043/10000000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-1432127/1250000000) (1432127/1250000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1280758689/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6431186783/10000000000) := sin_encl2 _ (1427/2048) (iadd (1280758689/2000000000) (6431186783/10000000000) (imul_nn (1283497/2000000) (1604373807/2500000000) pt55.2 hd2.1 (by norm_num)) (imul_px (-2738311/2000000000) (2738311/2000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1346387217/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2715502833/5000000000) := imul_nn (1346387217/2500000000) (2715502833/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4503710059/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2273768429/5000000000) := imul_nn (4503710059/10000000000) (2273768429/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3846387217/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7715502833/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4503710059/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2273768429/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1155309/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1160979/1048576) := imul_nn (1155309/1048576) (1160979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1131/1024) (2835/1048576) (by norm_num) hx3
  have hc3 : (2235857159/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2260015501/5000000000) := cos_encl2 _ (1131/1024) (isub (2235857159/5000000000) (2260015501/5000000000) (imul_nn (4495864443/10000000000) (4495880877/10000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-193201/80000000) (193201/80000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8920171987/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8944515363/10000000000) := sin_encl2 _ (1131/1024) (iadd (8920171987/10000000000) (8944515363/10000000000) (imul_nn (8932327351/10000000000) (8932359999/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_px (-3038841/2500000000) (3038841/2500000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (319960107/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1304820939/5000000000) := imul_nn (319960107/1250000000) (1304820939/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1021209847/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (258205993/500000000) := imul_nn (1021209847/2000000000) (258205993/500000000) hp3 hs3 (by norm_num)
  have hS3 : (4486307431/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2255080943/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4804879647/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4855828359/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1458177/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1465343/1048576) := imul_nn (1458177/1048576) (1465343/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2855/2048) (3583/1048576) (by norm_num) hx4
  have hc4 : (862348217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (358396449/2000000000) := cos_encl2 _ (2855/2048) (isub (862348217/5000000000) (358396449/2000000000) (imul_nn (879167103/5000000000) (1758344473/10000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-8409443/2500000000) (8409443/2500000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4919065877/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4925102903/5000000000) := sin_encl2 _ (2855/2048) (iadd (4919065877/5000000000) (4925102903/5000000000) (imul_nn (2461035011/2500000000) (2461049379/2500000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-600829/1000000000) (600829/1000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (170611761/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (895991337/10000000000) := imul_nn (170611761/2000000000) (895991337/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (152064893/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2462552039/5000000000) := imul_nn (152064893/312500000) (2462552039/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18798288529/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18936638881/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1447583587/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3659190199/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1692733/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1700803/1048576) := imul_nn (1692733/1048576) (1700803/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1657/1024) (4035/1048576) (by norm_num) hx5
  have hc5 : (-127984461/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-435059141/10000000000) := cos_encl2 _ (1657/1024) (isub (-127984461/2500000000) (-435059141/10000000000) (imul_py (-236750123/5000000000) (-473496739/10000000000) pt58.1 hd5.1 (by norm_num)) (imul_px (-19218799/5000000000) (19218799/5000000000) pt58.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2496721891/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9990605651/10000000000) := sin_encl2 _ (1657/1024) (iadd (2496721891/2500000000) (9990605651/10000000000) (imul_nn (9988709629/10000000000) (4994391793/5000000000) pt58.2 hd5.1 (by norm_num)) (imul_nx (-364413/2000000000) (364413/2000000000) pt58.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-228945653/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-96066613/5000000000) := imul_px (-228945653/10000000000) (-96066613/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (551308071/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (558492051/1250000000) := imul_nn (551308071/1250000000) (558492051/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4642335719/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3748901131/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9443150219/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4776174301/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1884667/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1893893/1048576) := imul_nn (1884667/1048576) (1893893/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1845/1024) (4613/1048576) (by norm_num) hx6
  have hc6 : (-582990171/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2246288851/10000000000) := cos_encl2 _ (1845/1024) (isub (-582990171/2500000000) (-2246288851/10000000000) (imul_py (-572283961/2500000000) (-2289113691/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-1070621/250000000) (1070621/250000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9724302683/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4872269037/5000000000) := sin_encl2 _ (1845/1024) (iadd (9724302683/10000000000) (4872269037/5000000000) (imul_nn (4867186639/5000000000) (9734467479/10000000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-2014119/2000000000) (2014119/2000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-238004819/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-904295753/10000000000) := imul_px (-238004819/2500000000) (-904295753/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (48934299/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3978192317/10000000000) := imul_nn (48934299/125000000) (3978192317/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (44043309/25000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8920104951/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11400522179/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23082889521/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (255849/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (257047/131072) := imul_nn (255849/131072) (257047/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4007/2048) (599/131072) (by norm_num) hx7
  have hc7 : (-951213029/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-744025793/2000000000) := cos_encl2 _ (4007/2048) (isub (-951213029/2500000000) (-744025793/2000000000) (imul_py (-1881255093/5000000000) (-752494179/2000000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-4234193/1000000000) (4234193/1000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9247886209/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4641186181/5000000000) := sin_encl2 _ (4007/2048) (iadd (9247886209/10000000000) (4641186181/5000000000) (imul_nn (9265080909/10000000000) (4632588831/5000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-171947/100000000) (171947/100000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1438099469/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1384861987/10000000000) := imul_px (-1438099469/10000000000) (-1384861987/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3442634971/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (219275519/625000000) := imul_nn (3442634971/10000000000) (219275519/625000000) hp7 hs7 (by norm_num)
  have hS7 : (16179224131/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3291069583/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26243679329/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1063651913/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1093633/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1098751/524288) := imul_nn (1093633/524288) (1098751/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2141/1024) (2559/524288) (by norm_num) hx8
  have hc8 : (-250568319/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-492659349/1000000000) := cos_encl2 _ (2141/1024) (isub (-250568319/500000000) (-492659349/1000000000) (imul_py (-496900953/1000000000) (-248447517/500000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-847137/200000000) (847137/200000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8653715979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (217558147/250000000) := sin_encl2 _ (2141/1024) (iadd (8653715979/10000000000) (217558147/250000000) (imul_nn (2169492311/2500000000) (1735614523/2000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-4850653/2000000000) (4850653/2000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-442946573/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-856872369/5000000000) := imul_px (-442946573/2500000000) (-856872369/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (3010246381/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1538369033/5000000000) := imul_nn (3010246381/10000000000) (1538369033/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (14407437839/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14741603177/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2925392571/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29668035891/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (577789/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (580611/262144) := imul_nn (577789/262144) (580611/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4525/2048) (1411/262144) (by norm_num) hx9
  have hc9 : (-6004547699/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-739753763/1250000000) := cos_encl2 _ (4525/2048) (isub (-6004547699/10000000000) (-739753763/1250000000) (imul_py (-74516651/125000000) (-5961245723/10000000000) pt62.1 hd9.1 (by norm_num)) (imul_px (-43215619/10000000000) (43215619/10000000000) pt62.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (499790753/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4030471273/5000000000) := sin_encl2 _ (4525/2048) (iadd (499790753/625000000) (4030471273/5000000000) (imul_nn (1003592393/1250000000) (160577109/200000000) pt62.2 hd9.1 (by norm_num)) (imul_nx (-4010887/1250000000) (4010887/1250000000) pt62.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-400303371/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1939102239/10000000000) := imul_px (-400303371/2000000000) (-1939102239/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2620183679/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (268698213/1000000000) := imul_nn (2620183679/10000000000) (268698213/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1550740123/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6401250469/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31874109389/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32355018021/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-6401250469/10000000000) (-3053019617/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1598685799/500000000) (81519479/25000000) hT hI9 (by norm_num)
  have e3 := icmul (-3602730339/2000000000) (-17451920151/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (944851727/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1809966443/2000000000) := iadd (944851727/1250000000) (1809966443/2000000000) (iadd (25572465511/10000000000) (13250876183/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12444689487/10000000000) (12902520477/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-16177509011/10000000000) (-7844019107/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (23581653111/10000000000) (2418283917/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3949888531/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5498376377/10000000000) := isub (3949888531/10000000000) (5498376377/10000000000) (isub (28132727701/10000000000) (1817501843/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (944851727/1250000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3949888531/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (65/128) (129/128) (699051/2097152) (944851727/1250000000) (3949888531/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (129/128) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (129/128) ≤ t ∧ t ≤ (81/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (732495/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (735921/1048576) := imul_nn (732495/1048576) (735921/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (717/1024) (1713/1048576) (by norm_num) hx2
  have hc2 : (7636626619/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1531538031/2000000000) := cos_encl2 _ (717/1024) (isub (7636626619/10000000000) (1531538031/2000000000) (imul_nn (1911788321/2500000000) (764716349/1000000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-2105333/2000000000) (2105333/2000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3215584619/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3228081663/5000000000) := sin_encl2 _ (717/1024) (iadd (3215584619/5000000000) (3228081663/5000000000) (imul_nn (3221830991/5000000000) (3221835291/5000000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-1561593/1250000000) (1561593/1250000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2685373319/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2707402957/5000000000) := imul_nn (2685373319/5000000000) (2707402957/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4522963121/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (913039589/2000000000) := imul_nn (4522963121/10000000000) (913039589/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7685373319/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7707402957/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4522963121/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (913039589/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (580489/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583287/524288) := imul_nn (580489/524288) (583287/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2273/2048) (1399/524288) (by norm_num) hx3
  have hc3 : (4423924849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4471738743/10000000000) := cos_encl2 _ (2273/2048) (isub (4423924849/10000000000) (4471738743/10000000000) (imul_nn (2223911939/5000000000) (2223919857/5000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-23899029/10000000000) (23899029/10000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8944478421/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1121030921/1250000000) := sin_encl2 _ (2273/2048) (iadd (8944478421/10000000000) (1121030921/1250000000) (imul_nn (8956346951/10000000000) (4478189419/5000000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-1186853/1000000000) (1186853/1000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2532325399/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2581760321/10000000000) := imul_nn (2532325399/10000000000) (2581760321/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5119962627/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5177821543/10000000000) := imul_nn (5119962627/10000000000) (5177821543/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17903072037/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3599313247/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2410731437/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (304469359/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1464991/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1471841/1048576) := imul_nn (1464991/1048576) (1471841/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (717/512) (3425/1048576) (by norm_num) hx4
  have hc4 : (1663622587/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1728012139/10000000000) := cos_encl2 _ (717/512) (isub (1663622587/10000000000) (1728012139/10000000000) (imul_nn (1695812839/10000000000) (1695821887/10000000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-8047563/2500000000) (8047563/2500000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9849568787/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1972139921/2000000000) := sin_encl2 _ (717/512) (iadd (9849568787/10000000000) (1972139921/2000000000) (imul_nn (9855107909/10000000000) (9855160483/10000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-2769561/5000000000) (2769561/5000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (51428177/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (216001569/2500000000) := imul_nn (51428177/625000000) (216001569/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4871733491/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2465175489/5000000000) := imul_nn (4871733491/10000000000) (2465175489/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18725922869/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18860572511/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14514659239/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7336685233/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (850401/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (854559/524288) := imul_nn (850401/524288) (854559/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1665/1024) (2079/524288) (by norm_num) hx5
  have hc5 : (-295557899/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-127981153/2500000000) := cos_encl2 _ (1665/1024) (isub (-295557899/5000000000) (-127981153/2500000000) (imul_py (-275761187/5000000000) (-137879509/2500000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-2474589/625000000) (2474589/625000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9982514073/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4993483283/5000000000) := sin_encl2 _ (1665/1024) (iadd (9982514073/10000000000) (4993483283/5000000000) (imul_nn (2496175267/2500000000) (9984779571/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-437399/2000000000) (437399/2000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-66088781/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-11303949/500000000) := imul_px (-66088781/2500000000) (-11303949/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4408533123/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4466308959/10000000000) := imul_nn (4408533123/10000000000) (4466308959/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3692313549/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18634493531/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9461596181/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (765587177/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (946737/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (951247/524288) := imul_nn (946737/524288) (951247/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3707/2048) (2255/524288) (by norm_num) hx6
  have hc6 : (-1205822603/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1164026173/5000000000) := cos_encl2 _ (3707/2048) (isub (-1205822603/5000000000) (-1164026173/5000000000) (imul_py (-2369859737/10000000000) (-473967563/2000000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-41785469/10000000000) (41785469/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9704847917/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2431330913/2500000000) := sin_encl2 _ (3707/2048) (iadd (9704847917/10000000000) (2431330913/2500000000) (imul_nn (9715040853/10000000000) (2428782679/2500000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-1274117/1250000000) (1274117/1250000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-246137589/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-937211547/10000000000) := imul_px (-246137589/2500000000) (-937211547/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (244181997/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3970348059/10000000000) := imul_nn (244181997/625000000) (3970348059/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17477017389/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (276520031/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11415052157/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5777506871/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2056375/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2066249/1048576) := imul_nn (2056375/1048576) (2066249/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2013/1024) (4937/1048576) (by norm_num) hx7
  have hc7 : (-3891760197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3804803697/10000000000) := cos_encl2 _ (2013/1024) (isub (-3891760197/10000000000) (-3804803697/10000000000) (imul_py (-153932131/400000000) (-3848260619/10000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-21728461/5000000000) (21728461/5000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9211652109/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (577999517/625000000) := sin_encl2 _ (2013/1024) (iadd (9211652109/10000000000) (577999517/625000000) (imul_nn (4614885519/5000000000) (9229873343/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-18118929/10000000000) (18118929/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-22983557/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1416383157/10000000000) := imul_px (-22983557/156250000) (-1416383157/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3429146399/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3495413847/10000000000) := imul_nn (3429146399/10000000000) (3495413847/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16006069741/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16280898827/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26259250713/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26605441331/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2197487/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2207761/1048576) := imul_nn (2197487/1048576) (2207761/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2151/1024) (5137/1048576) (by norm_num) hx8
  have hc8 : (-5095792391/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2505591529/5000000000) := cos_encl2 _ (2151/1024) (isub (-5095792391/10000000000) (-2505591529/5000000000) (imul_py (-5053518047/10000000000) (-2526728701/5000000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-5284293/1250000000) (5284293/1250000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4302136619/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1730778283/2000000000) := sin_encl2 _ (2151/1024) (iadd (4302136619/5000000000) (1730778283/2000000000) (imul_nn (172580611/200000000) (8629134103/10000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-386833/156250000) (386833/156250000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1801635407/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-43579243/250000000) := imul_px (-1801635407/10000000000) (-43579243/250000000) hp8 hc8 (by norm_num)
  have hi8 : (299304743/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3059613889/10000000000) := imul_nn (299304743/1000000000) (3059613889/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7102217167/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14537729107/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29252298143/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1483252761/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (580489/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (583287/262144) := imul_nn (580489/262144) (583287/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2273/1024) (1399/262144) (by norm_num) hx9
  have hc9 : (-1521465999/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3000369347/5000000000) := cos_encl2 _ (2273/1024) (isub (-1521465999/2500000000) (-3000369347/5000000000) (imul_py (-755418047/1250000000) (-3021629157/5000000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-2125981/500000000) (2125981/500000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (158698843/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3999779693/5000000000) := sin_encl2 _ (2273/1024) (iadd (158698843/200000000) (3999779693/5000000000) (imul_nn (3983597019/5000000000) (3983653749/5000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-2015743/625000000) (2015743/625000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-20286223/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1966202543/10000000000) := imul_px (-20286223/100000000) (-1966202543/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2599963809/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2666521067/10000000000) := imul_nn (2599963809/10000000000) (2666521067/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6087906017/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3142881641/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (497691593/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32331576287/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-3142881641/5000000000) (-1198556497/2000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (8025276937/2500000000) (32735720991/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-182576007/100000000) (-17695822887/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (3778871883/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9047115619/10000000000) := iadd (3778871883/5000000000) (9047115619/10000000000) (iadd (12907672233/5000000000) (13371469253/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2454187113/2000000000) (12728670647/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1010361759/625000000) (-15677285179/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (23399674281/10000000000) (23998689603/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3949531141/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (549478451/1000000000) := isub (3949531141/10000000000) (549478451/1000000000) (isub (3493527593/1250000000) (28894458791/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3778871883/5000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3949531141/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (65/128) (81/80) (699051/2097152) (3778871883/5000000000) (3949531141/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (321/320) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (321/320) ≤ t ∧ t ≤ (81/80) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (89/128) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (719/1024) := imul_nn (89/128) (719/1024) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1431/2048) (7/2048) (by norm_num) hx2
  have hc2 : (1908640893/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3839290103/5000000000) := cos_encl2 _ (1431/2048) (isub (1908640893/2500000000) (3839290103/5000000000) (imul_nn (3828274763/5000000000) (1914148563/2500000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-10992977/5000000000) (10992977/5000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3203127099/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6458631773/10000000000) := sin_encl2 _ (1431/2048) (iadd (3203127099/5000000000) (6458631773/10000000000) (imul_nn (3216212099/5000000000) (6432461773/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-2617/1000000) (2617/1000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5340298679/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (8640407/16000000) := imul_nn (5340298679/10000000000) (8640407/16000000) hp2 hc2 (by norm_num)
  have hi2 : (1120277227/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2271139557/5000000000) := imul_nn (1120277227/2500000000) (2271139557/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15340298679/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (24640407/16000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1120277227/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2271139557/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (577789/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583427/524288) := imul_nn (577789/524288) (583427/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (567/512) (2819/524288) (by norm_num) hx3
  have hc3 : (1105382429/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (903558173/2000000000) := cos_encl2 _ (567/512) (isub (1105382429/2500000000) (903558173/2000000000) (imul_nn (893925597/2000000000) (1117423149/2500000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-48098269/10000000000) (48098269/10000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (178426623/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8969525887/10000000000) := sin_encl2 _ (567/512) (iadd (178426623/200000000) (8969525887/10000000000) (imul_nn (1118170483/1250000000) (8945493173/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-12016357/5000000000) (12016357/5000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (25093243/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2586057157/10000000000) := imul_nn (25093243/100000000) (2586057157/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5063069681/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5134302871/10000000000) := imul_nn (5063069681/10000000000) (5134302871/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17849622979/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4496577883/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9544178589/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1935316397/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (728929/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (735903/524288) := imul_nn (728929/524288) (735903/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2861/2048) (3487/524288) (by norm_num) hx4
  have hc4 : (25999239/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1795003543/10000000000) := cos_encl2 _ (2861/2048) (isub (25999239/156250000) (1795003543/10000000000) (imul_nn (1729458293/10000000000) (864748273/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-65506997/10000000000) (65506997/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4918793033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9860809413/10000000000) := sin_encl2 _ (2861/2048) (iadd (4918793033/5000000000) (9860809413/10000000000) (imul_nn (4924544409/5000000000) (9849306661/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-359461/312500000) (359461/312500000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (203536971/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (887834213/10000000000) := imul_nn (203536971/2500000000) (887834213/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4813392017/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4877296201/10000000000) := imul_nn (4813392017/10000000000) (4877296201/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18663770863/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3774829149/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7178785303/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7276939093/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (1692891/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1708837/1048576) := imul_nn (1692891/1048576) (1708837/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1661/1024) (7973/1048576) (by norm_num) hx5
  have hc5 : (-117690349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-218281939/5000000000) := cos_encl2 _ (1661/1024) (isub (-117690349/2000000000) (-218281939/5000000000) (imul_py (-25625761/500000000) (-512500403/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-3037461/400000000) (3037461/400000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9982672089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2497688689/2500000000) := sin_encl2 _ (1661/1024) (iadd (9982672089/10000000000) (2497688689/2500000000) (imul_nn (9986569073/10000000000) (2496714443/2500000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-487123/1250000000) (487123/1250000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-259875493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-371853/19531250) := imul_px (-259875493/10000000000) (-371853/19531250) hp5 hc5 (by norm_num)
  have hi5 : (217675857/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4412175397/10000000000) := imul_nn (217675857/500000000) (4412175397/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1840389537/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18683757009/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9355543873/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18966053583/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (1884471/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1902281/1048576) := imul_nn (1884471/1048576) (1902281/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1849/1024) (8905/1048576) (by norm_num) hx6
  have hc6 : (-301217081/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2244466523/10000000000) := cos_encl2 _ (1849/1024) (isub (-301217081/1250000000) (-2244466523/10000000000) (imul_py (-1163571773/5000000000) (-18616477/80000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-41296551/5000000000) (41296551/5000000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9705337389/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4872607247/5000000000) := sin_encl2 _ (1849/1024) (iadd (9705337389/10000000000) (4872607247/5000000000) (imul_nn (4862550293/5000000000) (9725451297/10000000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-19763197/10000000000) (19763197/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-970096179/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-445501069/5000000000) := imul_px (-970096179/10000000000) (-445501069/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1926399053/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (49039567/125000000) := imul_nn (1926399053/5000000000) (49039567/125000000) hp6 hs6 (by norm_num)
  have hS6 : (17433799191/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17792754871/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5640971463/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22889218943/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (2046443/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2065941/1048576) := imul_nn (2046443/1048576) (2065941/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (251/128) (9749/1048576) (by norm_num) hx7
  have hc7 : (-3889177073/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1858519113/5000000000) := cos_encl2 _ (251/128) (isub (-3889177073/10000000000) (-1858519113/5000000000) (imul_py (-1901594919/5000000000) (-3803025461/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-17197447/2000000000) (17197447/2000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9212794387/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (185678269/200000000) := sin_encl2 _ (251/128) (iadd (9212794387/10000000000) (185678269/200000000) (imul_nn (4624077027/5000000000) (9248553783/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-35359667/10000000000) (35359667/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-180974163/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1362834729/10000000000) := imul_px (-180974163/1250000000) (-1362834729/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1688914047/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1728024653/5000000000) := imul_nn (1688914047/5000000000) (1728024653/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (15986005887/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8214960071/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12970856973/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26345268249/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (1093633/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1103871/524288) := imul_nn (1093633/524288) (1103871/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1073/512) (5119/524288) (by norm_num) hx8
  have hc8 : (-1273953969/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4926592313/10000000000) := cos_encl2 _ (1073/512) (isub (-1273953969/2500000000) (-4926592313/10000000000) (imul_py (-626415441/1250000000) (-5011084661/10000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-21123087/2500000000) (21123087/2500000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (860436489/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8702635667/10000000000) := sin_encl2 _ (1073/512) (iadd (860436489/1000000000) (8702635667/10000000000) (imul_nn (4326647019/5000000000) (8653706519/10000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-12232287/2500000000) (12232287/2500000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1772611267/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-421532129/2500000000) := imul_px (-1772611267/10000000000) (-421532129/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (368105987/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3027265979/10000000000) := imul_nn (368105987/1250000000) (3027265979/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (710669731/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7371895813/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14443280921/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7343133557/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2311083/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2332757/1048576) := imul_nn (2311083/1048576) (2332757/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4535/2048) (10837/1048576) (by norm_num) hx9
  have hc9 : (-3041570203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1183493529/2000000000) := cos_encl2 _ (4535/2048) (isub (-3041570203/5000000000) (-1183493529/2000000000) (imul_py (-46878627/78125000) (-1200028759/2000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-1653523/200000000) (1653523/200000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7937209949/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4030833199/5000000000) := sin_encl2 _ (4535/2048) (iadd (7937209949/10000000000) (4030833199/5000000000) (imul_nn (7999224559/10000000000) (1999912947/2500000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-6201461/1000000000) (6201461/1000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-498301027/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-476479721/2500000000) := imul_px (-498301027/2500000000) (-476479721/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2556444621/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (264148869/1000000000) := imul_nn (2556444621/10000000000) (264148869/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (763761907/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6418936371/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31443006463/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16007011459/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10 : (605495/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (611273/262144) := imul_nn (605495/262144) (611273/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4753/2048) (2889/262144) (by norm_num) hx10
  have hc10 : (-1724264201/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1683842409/2500000000) := cos_encl2 _ (4753/2048) (isub (-1724264201/2500000000) (-1683842409/2500000000) (imul_py (-6816420193/10000000000) (-6816006247/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-80636611/10000000000) (80636611/10000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7241292537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7391979779/10000000000) := sin_encl2 _ (4753/2048) (iadd (7241292537/10000000000) (7391979779/10000000000) (imul_nn (731641399/1000000000) (3658429163/5000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-75121453/10000000000) (75121453/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1071078947/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-82185691/400000000) := imul_px (-1071078947/5000000000) (-82185691/400000000) hp10 hc10 (by norm_num)
  have hi10 : (2208975391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1147938047/5000000000) := imul_nn (2208975391/10000000000) (1147938047/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5039016309/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10783230467/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16825990927/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8577474753/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-2653685623/5000000000) (-4881547049/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33757144297/10000000000) (138955091/40000000) hT hI10 (by norm_num)
  have e3 := icmul (-1071078947/500000000) (-82185691/40000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7028194111/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9310802951/10000000000) := iadd (7028194111/10000000000) (9310802951/10000000000) (iadd (28449773051/10000000000) (29857225701/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10109526469/10000000000) (682376303/625000000) hT hS10 (by norm_num)
  have f2 := imul_py (-844345171/500000000) (-1630017871/1000000000) hM hI10 (by norm_num)
  have f3 := icmul (2208975391/1000000000) (1147938047/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3450944239/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2857585179/5000000000) := isub (3450944239/10000000000) (2857585179/5000000000) (isub (26409705179/10000000000) (6951231067/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7028194111/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3450944239/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (65/128) (33/64) (81/80) (2605419/8388608) (7028194111/10000000000) (3450944239/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (159/160) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  rcases le_total t (321/320) with g1 | g1
  · 
    rcases le_total σ (65/128) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (65/128) with g3 | g3
    · 
      rcases le_total t (129/128) with g4 | g4
      · 
        exact bx2 σ t h1 g3 g1 g4
      · 
        exact bx3 σ t h1 g3 g4 h4
    · 
      exact bx4 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (159/160) ≤ |s.im| → |s.im| ≤ (81/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c25
end EM

#print axioms EM.RB_T120_c25.zeta_ne_zero_rect
