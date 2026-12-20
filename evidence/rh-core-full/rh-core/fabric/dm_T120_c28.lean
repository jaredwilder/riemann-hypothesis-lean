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

namespace RB_T120_c28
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

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((3812547299/5000000000) ≤ Real.cos (1441/2048) ∧ Real.cos (1441/2048) ≤ (7625094599/10000000000)) ∧ ((6469770657/10000000000) ≤ Real.sin (1441/2048) ∧ Real.sin (1441/2048) ≤ (3234885329/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2202027273/5000000000) ≤ Real.cos (2283/2048) ∧ Real.cos (2283/2048) ≤ (4404054547/10000000000)) ∧ ((179559799/200000000) ≤ Real.sin (2283/2048) ∧ Real.sin (2283/2048) ≤ (8977989951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((163323097/1000000000) ≤ Real.cos (2881/2048) ∧ Real.cos (2881/2048) ≤ (1633230971/10000000000)) ∧ ((9865726359/10000000000) ≤ Real.sin (2881/2048) ∧ Real.sin (2881/2048) ≤ (246643159/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-156159409/2500000000) ≤ Real.cos (3345/2048) ∧ Real.cos (3345/2048) ≤ (-124927527/2000000000)) ∧ ((2495118081/2500000000) ≤ Real.sin (3345/2048) ∧ Real.sin (3345/2048) ≤ (399218893/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2450420341/10000000000) ≤ Real.cos (931/512) ∧ Real.cos (931/512) ≤ (-122521017/500000000)) ∧ ((1939024911/2000000000) ≤ Real.sin (931/512) ∧ Real.sin (931/512) ≤ (2423781139/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3929275529/10000000000) ≤ Real.cos (1011/512) ∧ Real.cos (1011/512) ≤ (-491159441/1250000000)) ∧ ((2298923577/2500000000) ≤ Real.sin (1011/512) ∧ Real.sin (1011/512) ≤ (9195694309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-5137544627/10000000000) ≤ Real.cos (2161/1024) ∧ Real.cos (2161/1024) ≤ (-2568772313/5000000000)) ∧ ((4289686329/5000000000) ≤ Real.sin (2161/1024) ∧ Real.sin (2161/1024) ≤ (8579372659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1224944253/2000000000) ≤ Real.cos (4567/2048) ∧ Real.cos (4567/2048) ≤ (-382795079/625000000)) ∧ ((988115231/1250000000) ≤ Real.sin (4567/2048) ∧ Real.sin (4567/2048) ≤ (7904921849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-6933428807/10000000000) ≤ Real.cos (2393/1024) ∧ Real.cos (2393/1024) ≤ (-3466714403/5000000000)) ∧ ((56297487/78125000) ≤ Real.sin (2393/1024) ∧ Real.sin (2393/1024) ≤ (7206078337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((4355769627/10000000000) ≤ Real.cos (1147/1024) ∧ Real.cos (1147/1024) ≤ (1088942407/2500000000)) ∧ ((360060597/400000000) ≤ Real.sin (1147/1024) ∧ Real.sin (1147/1024) ≤ (4500757463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((1565751847/10000000000) ≤ Real.cos (2895/2048) ∧ Real.cos (2895/2048) ≤ (195718981/1250000000)) ∧ ((395066417/400000000) ≤ Real.sin (2895/2048) ∧ Real.sin (2895/2048) ≤ (4938330213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-702590221/10000000000) ≤ Real.cos (3361/2048) ∧ Real.cos (3361/2048) ≤ (-35129511/500000000)) ∧ ((4987643907/5000000000) ≤ Real.sin (3361/2048) ∧ Real.sin (3361/2048) ≤ (1995057563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-506162421/2000000000) ≤ Real.cos (3741/2048) ∧ Real.cos (3741/2048) ≤ (-316351513/1250000000)) ∧ ((1209306297/1250000000) ≤ Real.sin (3741/2048) ∧ Real.sin (3741/2048) ≤ (9674450377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-4014416829/10000000000) ≤ Real.cos (4063/2048) ∧ Real.cos (4063/2048) ≤ (-1003604207/2500000000)) ∧ ((4579422931/5000000000) ≤ Real.sin (4063/2048) ∧ Real.sin (4063/2048) ≤ (9158845863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-652635157/1250000000) ≤ Real.cos (2171/1024) ∧ Real.cos (2171/1024) ≤ (-1044216251/2000000000)) ∧ ((2132198257/2500000000) ≤ Real.sin (2171/1024) ∧ Real.sin (2171/1024) ≤ (8528793029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-6205454191/10000000000) ≤ Real.cos (1147/512) ∧ Real.cos (1147/512) ≤ (-620545419/1000000000)) ∧ ((3920852531/5000000000) ≤ Real.sin (1147/512) ∧ Real.sin (1147/512) ≤ (7841705063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-3505218163/5000000000) ≤ Real.cos (601/256) ∧ Real.cos (601/256) ≤ (-280417453/400000000)) ∧ ((7131183809/10000000000) ≤ Real.sin (601/256) ∧ Real.sin (601/256) ≤ (713118381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-1533840043/2000000000) ≤ Real.cos (5007/2048) ∧ Real.cos (5007/2048) ≤ (-3834600107/5000000000)) ∧ ((6417426903/10000000000) ≤ Real.sin (5007/2048) ∧ Real.sin (5007/2048) ≤ (802178363/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((7615609217/10000000000) ≤ Real.cos (361/512) ∧ Real.cos (361/512) ≤ (3807804609/5000000000)) ∧ ((1620233321/2500000000) ≤ Real.sin (361/512) ∧ Real.sin (361/512) ≤ (1296186657/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4377732979/10000000000) ≤ Real.cos (2289/2048) ∧ Real.cos (2289/2048) ≤ (218886649/500000000)) ∧ ((4495426953/5000000000) ≤ Real.sin (2289/2048) ∧ Real.sin (2289/2048) ≤ (8990853907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((99968797/625000000) ≤ Real.cos (361/256) ∧ Real.cos (361/256) ≤ (1599500753/10000000000)) ∧ ((2467812763/2500000000) ≤ Real.sin (361/256) ∧ Real.sin (361/256) ≤ (9871251053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-41476187/625000000) ≤ Real.cos (3353/2048) ∧ Real.cos (3353/2048) ≤ (-663618991/10000000000)) ∧ ((1995591239/2000000000) ≤ Real.sin (3353/2048) ∧ Real.sin (3353/2048) ≤ (2494489049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-3974129361/10000000000) ≤ Real.cos (2027/1024) ∧ Real.cos (2027/1024) ≤ (-49676617/125000000)) ∧ ((8961327/9765625) ≤ Real.sin (2027/1024) ∧ Real.sin (2027/1024) ≤ (9176398849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-6163246351/10000000000) ≤ Real.cos (4577/2048) ∧ Real.cos (4577/2048) ≤ (-123264927/200000000)) ∧ ((7874921867/10000000000) ≤ Real.sin (4577/2048) ∧ Real.sin (4577/2048) ≤ (1968730467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-6972033133/10000000000) ≤ Real.cos (4797/2048) ∧ Real.cos (4797/2048) ≤ (-1743008283/2500000000)) ∧ ((1792183619/2500000000) ≤ Real.sin (4797/2048) ∧ Real.sin (4797/2048) ≤ (7168734477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-7631466669/10000000000) ≤ Real.cos (4995/2048) ∧ Real.cos (4995/2048) ≤ (-1907866667/2500000000)) ∧ ((1615563301/2500000000) ≤ Real.sin (4995/2048) ∧ Real.sin (4995/2048) ≤ (1292450641/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2153589933/2500000000) ≤ Real.cos (5343/2048) ∧ Real.cos (5343/2048) ≤ (-8614359731/10000000000)) ∧ ((317416367/625000000) ≤ Real.sin (5343/2048) ∧ Real.sin (5343/2048) ≤ (5078661873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((236996043/312500000) ≤ Real.cos (727/1024) ∧ Real.cos (727/1024) ≤ (7583873377/10000000000)) ∧ ((651804147/1000000000) ≤ Real.sin (727/1024) ∧ Real.sin (727/1024) ≤ (6518041471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((4311765167/10000000000) ≤ Real.cos (9/8) ∧ Real.cos (9/8) ≤ (269485323/625000000)) ∧ ((451133797/500000000) ≤ Real.sin (9/8) ∧ Real.sin (9/8) ≤ (9022675941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((751513539/5000000000) ≤ Real.cos (727/512) ∧ Real.cos (727/512) ≤ (1503027079/10000000000)) ∧ ((4943200117/5000000000) ≤ Real.sin (727/512) ∧ Real.sin (727/512) ≤ (1977280047/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-261102949/1000000000) ≤ Real.cos (1879/1024) ∧ Real.cos (1879/1024) ≤ (-2611029489/10000000000)) ∧ ((4826554801/5000000000) ≤ Real.sin (1879/1024) ∧ Real.sin (1879/1024) ≤ (9653109603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2049606307/5000000000) ≤ Real.cos (2041/1024) ∧ Real.cos (2041/1024) ≤ (-4099212613/10000000000)) ∧ ((9121209127/10000000000) ≤ Real.sin (2041/1024) ∧ Real.sin (2041/1024) ≤ (1140151141/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-165753749/312500000) ≤ Real.cos (2181/1024) ∧ Real.cos (2181/1024) ≤ (-5304119967/10000000000)) ∧ ((2119350009/2500000000) ≤ Real.sin (2181/1024) ∧ Real.sin (2181/1024) ≤ (8477400037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-785691833/1250000000) ≤ Real.cos (4609/2048) ∧ Real.cos (4609/2048) ≤ (-6285534663/10000000000)) ∧ ((7777663787/10000000000) ≤ Real.sin (4609/2048) ∧ Real.sin (4609/2048) ≤ (1944415947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-7086634887/10000000000) ≤ Real.cos (2415/1024) ∧ Real.cos (2415/1024) ≤ (-3543317443/5000000000)) ∧ ((705546639/1000000000) ≤ Real.sin (2415/1024) ∧ Real.sin (2415/1024) ≤ (7055466391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-1548157157/2000000000) ≤ Real.cos (2515/1024) ∧ Real.cos (2515/1024) ≤ (-967598223/1250000000)) ∧ ((6330895311/10000000000) ≤ Real.sin (2515/1024) ∧ Real.sin (2515/1024) ≤ (395680957/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((3780775329/5000000000) ≤ Real.cos (1461/2048) ∧ Real.cos (1461/2048) ≤ (7561550659/10000000000)) ∧ ((1635981197/2500000000) ≤ Real.sin (1461/2048) ∧ Real.sin (1461/2048) ≤ (6543924789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((133226299/312500000) ≤ Real.cos (2315/2048) ∧ Real.cos (2315/2048) ≤ (4263241569/10000000000)) ∧ ((4522852289/5000000000) ≤ Real.sin (2315/2048) ∧ Real.sin (2315/2048) ≤ (9045704579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((1440241749/10000000000) ≤ Real.cos (2921/2048) ∧ Real.cos (2921/2048) ≤ (5760967/40000000)) ∧ ((1979148339/2000000000) ≤ Real.sin (2921/2048) ∧ Real.sin (2921/2048) ≤ (38655241/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-848631997/10000000000) ≤ Real.cos (3391/2048) ∧ Real.cos (3391/2048) ≤ (-212157999/2500000000)) ∧ ((249098153/250000000) ≤ Real.sin (3391/2048) ∧ Real.sin (3391/2048) ≤ (9963926121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-1347884667/5000000000) ≤ Real.cos (59/32) ∧ Real.cos (59/32) ≤ (-2695769333/10000000000)) ∧ ((9629788559/10000000000) ≤ Real.sin (59/32) ∧ Real.sin (59/32) ≤ (120372357/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-4179220133/10000000000) ≤ Real.cos (1025/512) ∧ Real.cos (1025/512) ≤ (-1044805033/2500000000)) ∧ ((4542414531/5000000000) ≤ Real.sin (1025/512) ∧ Real.sin (1025/512) ≤ (9084829063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-1346663211/2500000000) ≤ Real.cos (2191/1024) ∧ Real.cos (2191/1024) ≤ (-5386652843/10000000000)) ∧ ((4212599291/5000000000) ≤ Real.sin (2191/1024) ∧ Real.sin (2191/1024) ≤ (8425198583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-3182477133/5000000000) ≤ Real.cos (2315/1024) ∧ Real.cos (2315/1024) ≤ (-1272990853/2000000000)) ∧ ((1542560951/2000000000) ≤ Real.sin (2315/1024) ∧ Real.sin (2315/1024) ≤ (1928201189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-7162015697/10000000000) ≤ Real.cos (1213/512) ∧ Real.cos (1213/512) ≤ (-447625981/625000000)) ∧ ((218091713/312500000) ≤ Real.sin (1213/512) ∧ Real.sin (1213/512) ≤ (6978934817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-781139507/1000000000) ≤ Real.cos (5053/2048) ∧ Real.cos (5053/2048) ≤ (-7811395069/10000000000)) ∧ ((1560891313/2500000000) ≤ Real.sin (5053/2048) ∧ Real.sin (5053/2048) ≤ (6243565253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-2084346437/2500000000) ≤ Real.cos (1309/512) ∧ Real.cos (1309/512) ≤ (-8337385747/10000000000)) ∧ ((5521593873/10000000000) ≤ Real.sin (1309/512) ∧ Real.sin (1309/512) ≤ (2760796937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((7574317331/10000000000) ≤ Real.cos (1457/2048) ∧ Real.cos (1457/2048) ≤ (1893579333/2500000000)) ∧ ((3264571831/5000000000) ≤ Real.sin (1457/2048) ∧ Real.sin (1457/2048) ≤ (6529143663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((107132827/250000000) ≤ Real.cos (1155/1024) ∧ Real.cos (1155/1024) ≤ (4285313081/10000000000)) ∧ ((4517634663/5000000000) ≤ Real.sin (1155/1024) ∧ Real.sin (1155/1024) ≤ (9035269327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((1469226957/10000000000) ≤ Real.cos (2915/2048) ∧ Real.cos (2915/2048) ≤ (734613479/5000000000)) ∧ ((395659191/400000000) ≤ Real.sin (2915/2048) ∧ Real.sin (2915/2048) ≤ (309108743/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-407285359/5000000000) ≤ Real.cos (423/256) ∧ Real.cos (423/256) ≤ (-814570717/10000000000)) ∧ ((996676851/1000000000) ≤ Real.sin (423/256) ∧ Real.sin (423/256) ≤ (9966768511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-2653425033/10000000000) ≤ Real.cos (3767/2048) ∧ Real.cos (3767/2048) ≤ (-331678129/1250000000)) ∧ ((9641542179/10000000000) ≤ Real.sin (3767/2048) ∧ Real.sin (3767/2048) ≤ (482077109/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-2069628171/5000000000) ≤ Real.cos (4091/2048) ∧ Real.cos (4091/2048) ≤ (-4139256341/10000000000)) ∧ ((9103106993/10000000000) ≤ Real.sin (4091/2048) ∧ Real.sin (4091/2048) ≤ (4551553497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-3161718229/5000000000) ≤ Real.cos (4619/2048) ∧ Real.cos (4619/2048) ≤ (-6323436457/10000000000)) ∧ ((1549376021/2000000000) ≤ Real.sin (4619/2048) ∧ Real.sin (4619/2048) ≤ (3873440053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-8304889723/10000000000) ≤ Real.cos (653/256) ∧ Real.cos (653/256) ≤ (-4152444861/5000000000)) ∧ ((5570350679/10000000000) ≤ Real.sin (653/256) ∧ Real.sin (653/256) ≤ (139258767/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-1870517121/2000000000) ≤ Real.cos (5693/2048) ∧ Real.cos (5693/2048) ≤ (-2338146401/2500000000)) ∧ ((3539652879/10000000000) ≤ Real.sin (5693/2048) ∧ Real.sin (5693/2048) ≤ (44245661/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-2391713517/2500000000) ≤ Real.cos (5829/2048) ∧ Real.cos (5829/2048) ≤ (-9566854067/10000000000)) ∧ ((291123741/1000000000) ≤ Real.sin (5829/2048) ∧ Real.sin (5829/2048) ≤ (2911237411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((-973000879/1000000000) ≤ Real.cos (5957/2048) ∧ Real.cos (5957/2048) ≤ (-9730008789/10000000000)) ∧ ((2308014071/10000000000) ≤ Real.sin (5957/2048) ∧ Real.sin (5957/2048) ≤ (288501759/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-2462117183/2500000000) ≤ Real.cos (6077/2048) ∧ Real.cos (6077/2048) ≤ (-9848468731/10000000000)) ∧ ((1734261701/10000000000) ≤ Real.sin (6077/2048) ∧ Real.sin (6077/2048) ≤ (867130851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-4964561029/5000000000) ≤ Real.cos (3095/1024) ∧ Real.cos (3095/1024) ≤ (-9929122057/10000000000)) ∧ ((47540049/400000000) ≤ Real.sin (3095/1024) ∧ Real.sin (3095/1024) ≤ (594250613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-9977965063/10000000000) ≤ Real.cos (3149/1024) ∧ Real.cos (3149/1024) ≤ (-4988982531/5000000000)) ∧ ((165871413/2500000000) ≤ Real.sin (3149/1024) ∧ Real.sin (3149/1024) ≤ (663485653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 66 128 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 65 128 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (81/80) ≤ t) (h4 : t ≤ (651/640)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (81/80) ≤ t ∧ t ≤ (651/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (367951/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (369841/524288) := imul_nn (367951/524288) (369841/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1441/2048) (945/524288) (by norm_num) hx2
  have hc2 : (951677601/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3818378001/5000000000) := cos_encl2 _ (1441/2048) (isub (951677601/1250000000) (3818378001/5000000000) (imul_nn (7625082211/10000000000) (7625094599/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-11661403/10000000000) (11661403/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6456016337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1620878617/2500000000) := sin_encl2 _ (1441/2048) (iadd (6456016337/10000000000) (1620878617/2500000000) (imul_nn (6469760147/10000000000) (3234885329/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-1374381/1000000000) (1374381/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2677213137/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5400003229/10000000000) := imul_nn (2677213137/5000000000) (5400003229/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4540437783/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (286533633/625000000) := imul_nn (4540437783/10000000000) (286533633/625000000) hp2 hs2 (by norm_num)
  have hS2 : (7677213137/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15400003229/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4540437783/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (286533633/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1166013/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1171779/1048576) := imul_nn (1166013/1048576) (1171779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2283/2048) (2883/1048576) (by norm_num) hx3
  have hc3 : (2189676713/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (221436951/500000000) := cos_encl2 _ (2283/2048) (isub (2189676713/5000000000) (221436951/500000000) (imul_nn (4404037899/10000000000) (4404054547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24684473/10000000000) (24684473/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8965847317/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8990098649/10000000000) := sin_encl2 _ (2283/2048) (iadd (8965847317/10000000000) (8990098649/10000000000) (imul_nn (1795591203/2000000000) (8977989951/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6054349/5000000000) (6054349/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2506812003/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (639233603/2500000000) := imul_nn (2506812003/10000000000) (639233603/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (205287781/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (519043739/1000000000) := imul_nn (205287781/400000000) (519043739/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (17861238277/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17956937641/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2418158077/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4887487759/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (367881/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (369655/262144) := imul_nn (367881/262144) (369655/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2881/2048) (887/262144) (by norm_num) hx4
  have hc4 : (399959897/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1666613003/10000000000) := cos_encl2 _ (2881/2048) (isub (399959897/2500000000) (1666613003/10000000000) (imul_nn (81661081/500000000) (1633230971/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2086377/625000000) (2086377/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4930071811/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (493562631/500000000) := sin_encl2 _ (2881/2048) (iadd (4930071811/5000000000) (493562631/500000000) (imul_nn (4932834941/5000000000) (246643159/250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-276313/500000000) (276313/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (6330423/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (833306701/10000000000) := imul_nn (6330423/80000000) (833306701/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (304810247/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4935627487/10000000000) := imul_nn (304810247/625000000) (4935627487/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (582891911/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9395122171/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (727479813/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2942120601/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (106791/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (107289/65536) := imul_nn (106791/65536) (107289/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3345/2048) (249/65536) (by norm_num) hx5
  have hc5 : (-662557827/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-117342587/2000000000) := cos_encl2 _ (3345/2048) (isub (-662557827/10000000000) (-117342587/2000000000) (imul_py (-156159409/2500000000) (-312316563/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37920191/10000000000) (37920191/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9978027013/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4991422799/5000000000) := sin_encl2 _ (3345/2048) (iadd (9978027013/10000000000) (4991422799/5000000000) (imul_nn (4990200143/5000000000) (399218893/400000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2373273/10000000000) (2373273/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-296304983/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-129553707/5000000000) := imul_px (-296304983/10000000000) (-129553707/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2203275761/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (892893201/2000000000) := imul_nn (2203275761/5000000000) (892893201/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (18356236169/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (579098029/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9478073891/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1917506901/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (237785/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (238887/131072) := imul_nn (237785/131072) (238887/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (931/512) (551/131072) (by norm_num) hx6
  have hc6 : (-2491176671/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1204821179/5000000000) := cos_encl2 _ (931/512) (isub (-2491176671/10000000000) (-1204821179/5000000000) (imul_py (-2450420341/10000000000) (-76574959/312500000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4075633/1000000000) (4075633/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (484236891/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (15528681/16000000) := sin_encl2 _ (931/512) (iadd (484236891/500000000) (15528681/16000000) (imul_nn (9695038889/10000000000) (2423781139/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10301069/10000000000) (10301069/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-127127369/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-485028751/5000000000) := imul_px (-127127369/1250000000) (-485028751/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (779763233/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3962224721/10000000000) := imul_nn (779763233/2000000000) (3962224721/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17339217217/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8780539713/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22854963947/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23137293731/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2065551/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2075505/1048576) := imul_nn (2065551/1048576) (2075505/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1011/512) (4977/1048576) (by norm_num) hx7
  have hc7 : (-1986461157/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1942792241/5000000000) := cos_encl2 _ (1011/512) (isub (-1986461157/5000000000) (-1942792241/5000000000) (imul_py (-3929275529/10000000000) (-3929231267/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8729357/2000000000) (8729357/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1147117583/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9214344369/10000000000) := sin_encl2 _ (1011/512) (iadd (1147117583/1250000000) (9214344369/10000000000) (imul_nn (2298897681/2500000000) (9195694309/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-932503/500000000) (932503/500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1501624057/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1446454759/10000000000) := imul_px (-1501624057/10000000000) (-1446454759/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1708112327/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (348269613/1000000000) := imul_nn (1708112327/5000000000) (348269613/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (395939829/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16114624667/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26271188601/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26619989861/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (551927/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (554505/262144) := imul_nn (551927/262144) (554505/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2161/1024) (1289/262144) (by norm_num) hx8
  have hc8 : (-1035946129/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5095296499/10000000000) := cos_encl2 _ (2161/1024) (isub (-1035946129/2000000000) (-5095296499/10000000000) (imul_py (-5137544627/10000000000) (-5137482517/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-21093009/5000000000) (21093009/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8554006889/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (860463471/1000000000) := sin_encl2 _ (2161/1024) (iadd (8554006889/10000000000) (860463471/1000000000) (imul_nn (428963447/500000000) (8579372659/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25262051/10000000000) (25262051/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1831312073/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1772429079/10000000000) := imul_px (-1831312073/10000000000) (-1772429079/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2975561983/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3042199007/10000000000) := imul_nn (2975561983/10000000000) (3042199007/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (14006281087/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3585548897/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3655843823/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7415547217/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (583189/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (585963/262144) := imul_nn (583189/262144) (585963/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4567/2048) (1387/262144) (by norm_num) hx9
  have hc9 : (-6166546089/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-608281071/1000000000) := cos_encl2 _ (4567/2048) (isub (-6166546089/10000000000) (-608281071/1000000000) (imul_py (-1224944253/2000000000) (-3062317767/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-5228103/1250000000) (5228103/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (787240539/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7937327659/10000000000) := sin_encl2 _ (4567/2048) (iadd (787240539/1000000000) (7937327659/10000000000) (imul_nn (4940507/6250000) (7904921849/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-3240581/1000000000) (3240581/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-256939543/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-996547133/5000000000) := imul_px (-256939543/1250000000) (-996547133/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2579473009/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (661444287/2500000000) := imul_nn (2579473009/10000000000) (661444287/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (11950764743/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6174550661/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31826223593/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (504811969/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2444615/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2456249/1048576) := imul_nn (2444615/1048576) (2456249/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2393/1024) (5817/1048576) (by norm_num) hx10
  have hc10 : (-871675587/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1723336557/2500000000) := cos_encl2 _ (2393/1024) (isub (-871675587/1250000000) (-1723336557/2500000000) (imul_py (-6933428807/10000000000) (-6933322117/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-39975889/10000000000) (39975889/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1791876023/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7244541697/10000000000) := sin_encl2 _ (2393/1024) (iadd (1791876023/2500000000) (7244541697/10000000000) (imul_nn (1801491863/2500000000) (7206078337/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-60099/15625000) (60099/15625000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2205185213/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-214100337/1000000000) := imul_px (-2205185213/10000000000) (-214100337/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (111307701/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2290926301/10000000000) := imul_nn (111307701/500000000) (2290926301/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (974557953/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (319003061/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34052377613/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34598892317/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-319003061/625000000) (-599581553/1250000000) hM hS10 (by norm_num)
  have e2 := imul_nn (34478032333/10000000000) (35193560779/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2205185213/1000000000) (-214100337/100000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7322131227/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1797374931/2000000000) := iadd (7322131227/10000000000) (1797374931/2000000000) (iadd (29373983357/10000000000) (6079381671/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4933699637/5000000000) (2595887409/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-17299446159/10000000000) (-8380077303/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (111307701/50000000) (2290926301/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (371829087/1000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (1084291119/2000000000) := isub (371829087/1000000000) (1084291119/2000000000) (isub (665688847/250000000) (5536599159/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7322131227/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (371829087/1000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (65/128) (651/640) (331589/1048576) (7322131227/10000000000) (371829087/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (651/640) ≤ t) (h4 : t ≤ (327/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/640) ≤ t ∧ t ≤ (327/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (739011/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (742717/1048576) := imul_nn (739011/1048576) (742717/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1447/2048) (1853/1048576) (by norm_num) hx2
  have hc2 : (7594623081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1523516007/2000000000) := cos_encl2 _ (1447/2048) (isub (7594623081/10000000000) (1523516007/2000000000) (imul_nn (7606095619/10000000000) (7606107497/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-5736269/5000000000) (5736269/5000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6478630669/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6505523203/10000000000) := sin_encl2 _ (1447/2048) (iadd (6478630669/10000000000) (6505523203/10000000000) (imul_nn (6492071867/10000000000) (1298416401/2000000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-6720599/5000000000) (6720599/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5341206061/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5386443769/10000000000) := imul_nn (5341206061/10000000000) (5386443769/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (569542771/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4600100657/10000000000) := imul_nn (569542771/1250000000) (4600100657/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15341206061/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15386443769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (569542771/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4600100657/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (585889/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (588639/524288) := imul_nn (585889/524288) (588639/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1147/1024) (1375/524288) (by norm_num) hx3
  have hc3 : (2166073617/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4379377041/10000000000) := cos_encl2 _ (1147/1024) (isub (2166073617/5000000000) (4379377041/10000000000) (imul_nn (4355754647/10000000000) (1088942407/2500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-23607413/10000000000) (23607413/10000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8990060507/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9012938387/10000000000) := sin_encl2 _ (1147/1024) (iadd (8990060507/10000000000) (9012938387/10000000000) (imul_nn (140648187/156250000) (4500757463/5000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-11423461/10000000000) (11423461/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2479790423/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (632108813/2500000000) := imul_nn (2479790423/10000000000) (632108813/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2573027271/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5203623923/10000000000) := imul_nn (2573027271/5000000000) (5203623923/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4455249121/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17914879021/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (970239671/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (490186229/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1478619/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1485861/1048576) := imul_nn (1478619/1048576) (1485861/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2895/2048) (3621/1048576) (by norm_num) hx4
  have hc4 : (765817943/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1599858473/10000000000) := cos_encl2 _ (2895/2048) (isub (765817943/5000000000) (1599858473/10000000000) (imul_nn (1565742511/10000000000) (195718981/1250000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-272853/80000000) (272853/80000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1974238919/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4941033683/5000000000) := sin_encl2 _ (2895/2048) (iadd (1974238919/2000000000) (4941033683/5000000000) (imul_nn (1975320307/2000000000) (4938330213/5000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-270347/500000000) (270347/500000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (757568377/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (199982357/2500000000) := imul_nn (757568377/10000000000) (199982357/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1220607479/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2470517431/5000000000) := imul_nn (1220607479/2500000000) (2470517431/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18578564861/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18714808449/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7292413313/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7372379721/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1716623/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1725041/1048576) := imul_nn (1716623/1048576) (1725041/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3361/2048) (4209/1048576) (by norm_num) hx5
  have hc5 : (-371315589/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-331271801/5000000000) := cos_encl2 _ (3361/2048) (isub (-371315589/5000000000) (-331271801/5000000000) (imul_py (-702590221/10000000000) (-702584559/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-40040957/10000000000) (40040957/10000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9972387243/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9978108023/10000000000) := sin_encl2 _ (3361/2048) (iadd (9972387243/10000000000) (9978108023/10000000000) (imul_nn (9975207451/10000000000) (1995057563/2000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-176263/625000000) (176263/625000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-332114889/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-292596173/10000000000) := imul_px (-332114889/10000000000) (-292596173/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (550507607/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4462347297/10000000000) := imul_nn (550507607/1250000000) (4462347297/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4561612493/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4605553069/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9494443741/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19207106739/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1910889/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1919895/1048576) := imul_nn (1910889/1048576) (1919895/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3741/2048) (4503/1048576) (by norm_num) hx6
  have hc6 : (-2572358021/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2489242851/10000000000) := cos_encl2 _ (3741/2048) (isub (-2572358021/10000000000) (-2489242851/10000000000) (imul_py (-506162421/2000000000) (-2530788767/10000000000) pt31.1 hd6.1 (by norm_num)) (imul_px (-10386479/2500000000) (10386479/2500000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (483174643/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1937063737/2000000000) := sin_encl2 _ (3741/2048) (iadd (483174643/500000000) (1937063737/2000000000) (imul_nn (604647573/625000000) (9674450377/10000000000) pt31.2 hd6.1 (by norm_num)) (imul_nx (-2717077/2500000000) (2717077/2500000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-105016111/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1002102529/10000000000) := imul_px (-105016111/1000000000) (-1002102529/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3890263513/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (790803219/2000000000) := imul_nn (3890263513/10000000000) (790803219/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (8598144431/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17420109747/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4575830199/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11580561417/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1037721/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1042535/524288) := imul_nn (1037721/524288) (1042535/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4063/2048) (2407/524288) (by norm_num) hx7
  have hc7 : (-2028232491/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-124135199/312500000) := cos_encl2 _ (4063/2048) (isub (-2028232491/5000000000) (-124135199/312500000) (imul_py (-4014416829/10000000000) (-4014374521/10000000000) pt32.1 hd7.1 (by norm_num)) (imul_px (-42048153/10000000000) (42048153/10000000000) pt32.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9140319199/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2294319001/2500000000) := sin_encl2 _ (4063/2048) (iadd (9140319199/10000000000) (2294319001/2500000000) (imul_nn (457937467/500000000) (9158845863/10000000000) pt32.2 hd7.1 (by norm_num)) (imul_nx (-18430141/10000000000) (18430141/10000000000) pt32.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1533200229/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-369686363/2500000000) := imul_px (-1533200229/10000000000) (-369686363/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (85064797/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (4335857/12500000) := imul_nn (85064797/250000000) (4335857/12500000) hp7 hs7 (by norm_num)
  have hS7 : (15663088633/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3188272859/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (210253943/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13314904217/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2217929/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2228279/1048576) := imul_nn (2217929/1048576) (2228279/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2171/1024) (5175/1048576) (by norm_num) hx8
  have hc8 : (-5263173107/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5178925819/10000000000) := cos_encl2 _ (2171/1024) (isub (-5263173107/10000000000) (-5178925819/10000000000) (imul_py (-652635157/1250000000) (-522101767/1000000000) pt33.1 hd8.1 (by norm_num)) (imul_px (-42091851/10000000000) (42091851/10000000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4251460871/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8554560447/10000000000) := sin_encl2 _ (2171/1024) (iadd (4251460871/5000000000) (8554560447/10000000000) (imul_nn (213217229/250000000) (8528793029/10000000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-12883709/5000000000) (12883709/5000000000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-37216269/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-900760017/5000000000) := imul_px (-37216269/200000000) (-900760017/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (92430991/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (120979803/400000000) := imul_nn (92430991/312500000) (120979803/400000000) hp8 hs8 (by norm_num)
  have hS8 : (13802275183/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14139844261/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29239534587/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29654303509/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (585889/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (588639/262144) := imul_nn (585889/262144) (588639/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1147/512) (1375/262144) (by norm_num) hx9
  have hc9 : (-6246585571/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6164237447/10000000000) := cos_encl2 _ (1147/512) (isub (-6246585571/10000000000) (-6164237447/10000000000) (imul_py (-6205454191/10000000000) (-6205368827/10000000000) pt34.1 hd9.1 (by norm_num)) (imul_px (-2056569/500000000) (2056569/500000000) pt34.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7809048287/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3937126983/5000000000) := sin_encl2 _ (1147/512) (iadd (7809048287/10000000000) (3937126983/5000000000) (imul_nn (784159719/1000000000) (7841705063/10000000000) pt34.2 hd9.1 (by norm_num)) (imul_nx (-32548903/10000000000) (32548903/10000000000) pt34.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-260274523/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1009887279/5000000000) := imul_px (-260274523/1250000000) (-1009887279/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (511742683/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1312376287/5000000000) := imul_nn (511742683/2000000000) (1312376287/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (11720078999/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (12120069703/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15899124001/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32279056083/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2455933/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2467459/1048576) := imul_nn (2455933/1048576) (2467459/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (601/256) (5763/1048576) (by norm_num) hx10
  have hc10 : (-1762407373/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6971137279/10000000000) := cos_encl2 _ (601/256) (isub (-1762407373/2500000000) (-6971137279/10000000000) (imul_py (-3505218163/5000000000) (-1402066089/2000000000) pt35.1 hd10.1 (by norm_num)) (imul_px (-19596583/5000000000) (19596583/5000000000) pt35.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7092546571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (112026771/156250000) := sin_encl2 _ (601/256) (iadd (7092546571/10000000000) (112026771/156250000) (imul_nn (1426215221/2000000000) (713118381/1000000000) pt35.2 hd10.1 (by norm_num)) (imul_nx (-19264767/5000000000) (19264767/5000000000) pt35.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2229289621/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2165164481/10000000000) := imul_px (-2229289621/10000000000) (-2165164481/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (88114919/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2267263487/10000000000) := imul_nn (88114919/400000000) (2267263487/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4745394689/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4977452611/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34001120977/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3454631957/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp37 rp38 h1 h2
  have hx11 : (2557591/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2569577/1048576) := imul_nn (2557591/1048576) (2569577/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5007/2048) (5993/1048576) (by norm_num) hx11
  have hc11 : (-3852939093/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-954049623/1250000000) := cos_encl2 _ (5007/2048) (isub (-3852939093/5000000000) (-954049623/1250000000) (imul_py (-1533840043/2000000000) (-1533814991/2000000000) pt36.1 hd11.1 (by norm_num)) (imul_px (-36677971/10000000000) (36677971/10000000000) pt36.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6373489769/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6461259223/10000000000) := sin_encl2 _ (5007/2048) (iadd (6373489769/10000000000) (6461259223/10000000000) (imul_nn (802165261/1250000000) (802178363/1250000000) pt36.2 hd11.1 (by norm_num)) (imul_nx (-43832319/10000000000) (43832319/10000000000) pt36.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2323410633/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2258543541/10000000000) := imul_px (-2323410633/10000000000) (-2258543541/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (117875847/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (15219873/78125000) := imul_nn (117875847/625000000) (15219873/78125000) hp11 hs11 (by norm_num)
  have hS11 : (1433475749/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7696361681/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35887134529/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (18247231657/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-3848180841/10000000000) (-1763847113/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (36503944653/10000000000) (37292779699/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-25557516963/10000000000) (-24843978951/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7098246849/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4460553261/5000000000) := iadd (7098246849/10000000000) (4460553261/5000000000) (iadd (8163940953/2500000000) (33765085473/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7290568067/10000000000) (7864719593/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-18247231657/10000000000) (-706527961/400000000) hM hI11 (by norm_num)
  have f3 := icmul (1296634317/625000000) (167418603/78125000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (881046477/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2682901089/5000000000) := isub (881046477/2500000000) (2682901089/5000000000) (isub (6238441773/2500000000) (20889561/8000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7098246849/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (881046477/2500000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (1/2) (65/128) (327/320) (5058523/16777216) (7098246849/10000000000) (881046477/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (81/80) ≤ t) (h4 : t ≤ (327/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (81/80) ≤ t ∧ t ≤ (327/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (367951/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371377/524288) := imul_nn (367951/524288) (371377/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (361/512) (1713/524288) (by norm_num) hx2
  have hc2 : (7594393491/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1527356859/2000000000) := cos_encl2 _ (361/512) (isub (7594393491/10000000000) (1527356859/2000000000) (imul_nn (951946071/1250000000) (3807804609/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-21175077/10000000000) (21175077/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (64560163/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1626453919/2500000000) := sin_encl2 _ (361/512) (iadd (64560163/100000000) (1626453919/2500000000) (imul_nn (6480898691/10000000000) (1296186657/2000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-24882391/10000000000) (24882391/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5312200121/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5370859807/10000000000) := imul_nn (5312200121/10000000000) (5370859807/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2257958493/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4575462993/10000000000) := imul_nn (2257958493/5000000000) (4575462993/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15312200121/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15370859807/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2257958493/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4575462993/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3 : (583189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (588779/524288) := imul_nn (583189/524288) (588779/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2289/2048) (2795/524288) (by norm_num) hx3
  have hc3 : (2164870087/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4425663577/10000000000) := cos_encl2 _ (2289/2048) (isub (2164870087/5000000000) (4425663577/10000000000) (imul_nn (4377670771/10000000000) (218886649/500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-47930597/10000000000) (47930597/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4483694139/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (360567671/400000000) := sin_encl2 _ (2289/2048) (iadd (4483694139/5000000000) (360567671/400000000) (imul_nn (4495363073/5000000000) (8990853907/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-5834467/2500000000) (5834467/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2457231531/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (506664399/2000000000) := imul_nn (2457231531/10000000000) (506664399/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5089208207/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2579935177/5000000000) := imul_nn (5089208207/10000000000) (2579935177/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4442357913/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8952090901/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9605125193/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9735333347/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (1471805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1485507/1048576) := imul_nn (1471805/1048576) (1485507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (361/256) (6851/1048576) (by norm_num) hx4
  have hc4 : (1534971581/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (207999473/1250000000) := cos_encl2 _ (361/256) (isub (1534971581/10000000000) (207999473/1250000000) (imul_nn (399866653/2500000000) (1599500753/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-64495031/10000000000) (64495031/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9860589823/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2470425397/2500000000) := sin_encl2 _ (361/256) (iadd (9860589823/10000000000) (2470425397/2500000000) (imul_nn (4935520179/5000000000) (9871251053/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-2090107/2000000000) (2090107/2000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (75103993/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (823035917/10000000000) := imul_nn (75103993/1000000000) (823035917/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (482464743/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4887629767/10000000000) := imul_nn (482464743/1000000000) (4887629767/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9260235791/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18727217719/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14429772623/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7311481557/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (1708713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1724759/1048576) := imul_nn (1708713/1048576) (1724759/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3353/2048) (8023/1048576) (by norm_num) hx5
  have hc5 : (-739963619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-293627469/5000000000) := cos_encl2 _ (3353/2048) (isub (-739963619/10000000000) (-293627469/5000000000) (imul_py (-41476187/625000000) (-132719913/2000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-76344627/10000000000) (76344627/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4986293279/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495758441/2500000000) := sin_encl2 _ (3353/2048) (iadd (4986293279/5000000000) (2495758441/2500000000) (imul_nn (4988832063/5000000000) (2494489049/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-79337/156250000) (79337/156250000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-326787051/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-128053111/5000000000) := imul_px (-326787051/10000000000) (-128053111/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (869823753/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4408765607/10000000000) := imul_nn (869823753/2000000000) (4408765607/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18193684531/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18471111497/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4694722847/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19031728721/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6 : (237785/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (240039/131072) := imul_nn (237785/131072) (240039/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3733/2048) (1127/131072) (by norm_num) hx6
  have hc6 : (-1288135267/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2409641451/10000000000) := cos_encl2 _ (3733/2048) (isub (-1288135267/5000000000) (-2409641451/10000000000) (imul_py (-2493002071/10000000000) (-1246454957/5000000000) pt51.1 hd6.1 (by norm_num)) (imul_px (-83268463/10000000000) (83268463/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2415617223/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (75825767/78125000) := sin_encl2 _ (3733/2048) (iadd (2415617223/2500000000) (75825767/78125000) (imul_nn (9683904541/10000000000) (9684262527/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_nx (-21435649/10000000000) (21435649/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1037138313/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-478286413/5000000000) := imul_px (-1037138313/10000000000) (-478286413/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (59934067/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3907257137/10000000000) := imul_nn (59934067/156250000) (3907257137/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8578273109/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17514538671/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5653667919/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11469492929/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (516485/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (521339/262144) := imul_nn (516485/262144) (521339/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2027/1024) (2427/262144) (by norm_num) hx7
  have hc7 : (-2029543471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-243062591/625000000) := cos_encl2 _ (2027/1024) (isub (-2029543471/5000000000) (-243062591/625000000) (imul_py (-3974129361/10000000000) (-3973959037/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-84957581/10000000000) (84957581/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9139212003/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9213192413/10000000000) := sin_encl2 _ (2027/1024) (iadd (9139212003/10000000000) (9213192413/10000000000) (imul_nn (9176005567/10000000000) (9176398849/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-9198391/2500000000) (9198391/2500000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-188880539/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-712942123/5000000000) := imul_px (-188880539/1250000000) (-712942123/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (209428091/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1714861271/5000000000) := imul_nn (209428091/625000000) (1714861271/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7822750953/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (643546177/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6491380283/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (65921771/25000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8 : (551927/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (557065/262144) := imul_nn (551927/262144) (557065/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1083/512) (2569/262144) (by norm_num) hx8
  have hc8 : (-526320533/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-203811813/400000000) := cos_encl2 _ (1083/512) (isub (-526320533/1000000000) (-203811813/400000000) (imul_py (-1294843671/2500000000) (-5179125971/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-41915323/5000000000) (41915323/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8503016397/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8604942469/10000000000) := sin_encl2 _ (1083/512) (iadd (8503016397/10000000000) (8604942469/10000000000) (imul_nn (267305439/312500000) (4277092409/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-50757651/10000000000) (50757651/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1830838731/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1743867201/10000000000) := imul_px (-1830838731/10000000000) (-1743867201/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2910161327/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (374160349/1250000000) := imul_nn (2910161327/10000000000) (374160349/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (552586527/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1793098403/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28875682459/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3670248899/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9 : (2332491/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2354357/1048576) := imul_nn (2332491/1048576) (2354357/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4577/2048) (10933/1048576) (by norm_num) hx9
  have hc9 : (-780669299/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3040401649/5000000000) := cos_encl2 _ (4577/2048) (isub (-780669299/1250000000) (-3040401649/5000000000) (imul_py (-6163246351/10000000000) (-6162911339/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_px (-82108041/10000000000) (82108041/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1952558149/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (496198943/625000000) := sin_encl2 _ (4577/2048) (iadd (1952558149/2500000000) (496198943/625000000) (imul_nn (984311727/1250000000) (1968730467/2500000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-3213061/500000000) (3213061/500000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-409271041/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-122407913/625000000) := imul_px (-409271041/2000000000) (-122407913/625000000) hp9 hc9 (by norm_num)
  have hi9 : (1257773653/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1300677881/5000000000) := imul_nn (1257773653/5000000000) (1300677881/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1176830797/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1548282577/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6278245953/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15981673477/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2444615/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2467513/1048576) := imul_nn (2444615/1048576) (2467513/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4797/2048) (11449/1048576) (by norm_num) hx10
  have hc10 : (-7050305801/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3446672437/5000000000) := cos_encl2 _ (4797/2048) (isub (-7050305801/10000000000) (-3446672437/5000000000) (imul_py (-6972033133/10000000000) (-3485808771/5000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-19568167/2500000000) (19568167/2500000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7092182199/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7244859439/10000000000) := sin_encl2 _ (4797/2048) (iadd (7092182199/10000000000) (7244859439/10000000000) (imul_nn (7168307161/10000000000) (7168734477/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_nx (-38062481/5000000000) (38062481/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1094877761/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1051416519/5000000000) := imul_px (-1094877761/5000000000) (-1051416519/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2163488889/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1125090983/5000000000) := imul_nn (2163488889/10000000000) (1125090983/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (74832441/78125000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5141713789/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16777359327/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (855338223/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11 : (1272751/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1284689/524288) := imul_nn (1272751/524288) (1284689/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (4995/2048) (5969/524288) (by norm_num) hx11
  have hc11 : (-770503919/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7557399561/10000000000) := cos_encl2 _ (4995/2048) (isub (-770503919/1000000000) (-7557399561/10000000000) (imul_py (-7631466669/10000000000) (-3815486041/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-73572521/10000000000) (73572521/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6374950419/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6549137179/10000000000) := sin_encl2 _ (4995/2048) (iadd (6374950419/10000000000) (6549137179/10000000000) (imul_nn (6461834393/10000000000) (1292450641/2000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-43441987/5000000000) (43441987/5000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2280041783/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-87793843/400000000) := imul_px (-2280041783/10000000000) (-87793843/400000000) hp11 hc11 (by norm_num)
  have hi11 : (231429389/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (121124517/625000000) := imul_nn (231429389/1250000000) (121124517/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1459702133/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8088581503/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17703076883/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4518940149/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12 : (2638183/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2663065/1048576) := imul_nn (2638183/1048576) (2663065/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5177/2048) (12441/1048576) (by norm_num) hx12
  have hc12 : (-8243212913/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2026492369/2500000000) := cos_encl2 _ (5177/2048) (isub (-8243212913/10000000000) (-2026492369/2500000000) (imul_py (-817487889/1000000000) (-8174303499/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-68334023/10000000000) (68334023/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (707757541/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (366028129/625000000) := sin_encl2 _ (5177/2048) (iadd (707757541/1250000000) (366028129/625000000) (imul_nn (1151810501/2000000000) (5759457887/10000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-96992177/10000000000) (96992177/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2333860993/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2250877519/10000000000) := imul_px (-2333860993/10000000000) (-2250877519/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (786124617/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (829054187/5000000000) := imul_nn (786124617/5000000000) (829054187/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (620581209/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (364856499/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36978403/10000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18904814783/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13 : (2722853/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2748379/1048576) := imul_nn (2722853/1048576) (2748379/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5343/2048) (12763/1048576) (by norm_num) hx13
  have hc13 : (-8676175911/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8551905437/10000000000) := cos_encl2 _ (5343/2048) (isub (-8676175911/10000000000) (-8551905437/10000000000) (imul_py (-2153589933/2500000000) (-538357601/625000000) pt72.1 hd13.1 (by norm_num)) (imul_px (-61816179/10000000000) (61816179/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4973433873/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2591756833/5000000000) := sin_encl2 _ (5343/2048) (iadd (4973433873/10000000000) (2591756833/5000000000) (imul_nn (2539142833/5000000000) (5078661873/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-104851793/10000000000) (104851793/10000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2358599717/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-11393459/50000000) := imul_px (-2358599717/10000000000) (-11393459/50000000) hp13 hc13 (by norm_num)
  have hi13 : (662596369/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (176140877/1250000000) := imul_nn (662596369/5000000000) (176140877/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (521209991/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (444876523/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (19151797869/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (19609378291/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-175170131/1000000000) (-631152723/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9695597671/2500000000) (40076666883/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-30661796321/10000000000) (-148114967/50000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6368893053/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (9191368037/10000000000) := iadd (6368893053/10000000000) (9191368037/10000000000) (iadd (18515344687/5000000000) (38814361437/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2638625579/10000000000) (454608197/1250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-4825745439/2500000000) (-3710660837/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (8613752797/5000000000) (2289831401/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (718319639/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2856170869/5000000000) := isub (718319639/2500000000) (2856170869/5000000000) (isub (5297982441/2500000000) (5734961833/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6368893053/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (718319639/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (33/64) (327/320) (2280425/8388608) (6368893053/10000000000) (718319639/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (327/320) ≤ t) (h4 : t ≤ (657/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (327/320) ≤ t ∧ t ≤ (657/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (185679/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (186545/262144) := imul_nn (185679/262144) (186545/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (727/1024) (433/262144) (by norm_num) hx2
  have hc2 : (1893274191/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7594639643/10000000000) := cos_encl2 _ (727/1024) (isub (1893274191/2500000000) (7594639643/10000000000) (imul_nn (758386303/1000000000) (7583873377/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_px (-5383133/5000000000) (5383133/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6505505809/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (81632103/125000000) := sin_encl2 _ (727/1024) (iadd (6505505809/10000000000) (81632103/125000000) (imul_nn (3259016289/5000000000) (6518041471/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_px (-12526769/10000000000) (12526769/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (332879179/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5370222459/10000000000) := imul_nn (332879179/625000000) (5370222459/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4575243127/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4617810177/10000000000) := imul_nn (4575243127/10000000000) (4617810177/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (957879179/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15370222459/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4575243127/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4617810177/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (588359/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (591289/524288) := imul_nn (588359/524288) (591289/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (9/8) (1465/524288) (by norm_num) hx3
  have hc3 : (4286536579/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4336976923/10000000000) := cos_encl2 _ (9/8) (isub (4286536579/10000000000) (4336976923/10000000000) (imul_nn (2155874167/5000000000) (269485323/625000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-5042351/2000000000) (5042351/2000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9010592497/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9034724159/10000000000) := sin_encl2 _ (9/8) (iadd (9010592497/10000000000) (9034724159/10000000000) (imul_nn (1804528143/2000000000) (9022675941/10000000000) pt76.2 hd3.1 (by norm_num)) (imul_px (-6024109/5000000000) (6024109/5000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1226841077/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (100158221/400000000) := imul_nn (1226841077/5000000000) (100158221/400000000) hp3 hc3 (by norm_num)
  have hi3 : (2578903691/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1304050487/2500000000) := imul_nn (2578903691/5000000000) (1304050487/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8889874509/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (279284031/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9733050509/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (78672097/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1485433/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1492359/1048576) := imul_nn (1485433/1048576) (1492359/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (727/512) (3463/1048576) (by norm_num) hx4
  have hc4 : (1470368311/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1535677649/10000000000) := cos_encl2 _ (727/512) (isub (1470368311/10000000000) (1535677649/10000000000) (imul_nn (1503018881/10000000000) (1503027079/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-3265057/1000000000) (3265057/1000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9881382459/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4945682047/5000000000) := sin_encl2 _ (727/512) (iadd (9881382459/10000000000) (4945682047/5000000000) (imul_nn (4943173159/5000000000) (1977280047/2000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-4963859/10000000000) (4963859/10000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (727264583/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (23994969/312500000) := imul_nn (727264583/10000000000) (23994969/312500000) hp4 hc4 (by norm_num)
  have hi4 : (195498759/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4945683227/10000000000) := imul_nn (195498759/400000000) (4945683227/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18507013601/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (582563031/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3655129871/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1847461919/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (862267/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (866245/524288) := imul_nn (862267/524288) (866245/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (211/128) (1989/524288) (by norm_num) hx5
  have hc5 : (-81345479/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-737803453/10000000000) := cos_encl2 _ (211/128) (isub (-81345479/1000000000) (-737803453/10000000000) (imul_py (-775631913/10000000000) (-77562633/1000000000) pt78.1 hd5.1 (by norm_num)) (imul_px (-37822877/10000000000) (37822877/10000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4983430053/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2493204227/2500000000) := sin_encl2 _ (211/128) (iadd (4983430053/5000000000) (2493204227/2500000000) (imul_nn (4984901317/5000000000) (498493719/500000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-45977/156250000) (45977/156250000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-363788183/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-65166569/2000000000) := imul_px (-363788183/10000000000) (-65166569/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4401619931/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4459981037/10000000000) := imul_nn (4401619931/10000000000) (4459981037/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9071612709/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18316184147/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3804427883/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19239676389/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (959745/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (964351/524288) := imul_nn (959745/524288) (964351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1879/1024) (2303/524288) (by norm_num) hx6
  have hc6 : (-265343197/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1284300909/5000000000) := cos_encl2 _ (1879/1024) (isub (-265343197/1000000000) (-1284300909/5000000000) (imul_py (-261102949/1000000000) (-1305502149/5000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-530031/125000000) (530031/125000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9641547201/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4832289437/5000000000) := sin_encl2 _ (1879/1024) (iadd (9641547201/10000000000) (4832289437/5000000000) (imul_nn (1206627059/1250000000) (9653109603/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_nx (-11469271/10000000000) (11469271/10000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-541629711/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-41362013/400000000) := imul_px (-541629711/5000000000) (-41362013/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1940714389/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (39455491/100000000) := imul_nn (1940714389/5000000000) (39455491/100000000) hp6 hs6 (by norm_num)
  have hS6 : (4264991499/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8641066911/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22903568193/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23185225489/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2085069/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2094899/1048576) := imul_nn (2085069/1048576) (2094899/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2041/1024) (4915/1048576) (by norm_num) hx7
  have hc7 : (-4141966543/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1014103413/2500000000) := cos_encl2 _ (2041/1024) (isub (-4141966543/10000000000) (-1014103413/2500000000) (imul_py (-2049606307/5000000000) (-4099167581/10000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-42753929/10000000000) (42753929/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1137736831/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4570211703/5000000000) := sin_encl2 _ (2041/1024) (iadd (1137736831/1250000000) (4570211703/5000000000) (imul_nn (4560554463/5000000000) (1140151141/1250000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-9607139/5000000000) (9607139/5000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-782758397/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1510047937/10000000000) := imul_px (-782758397/5000000000) (-1510047937/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3388287887/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1727378311/5000000000) := imul_nn (3388287887/10000000000) (1727378311/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7747224601/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3154417177/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (328648201/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26639982111/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2228149/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2238539/1048576) := imul_nn (2228149/1048576) (2238539/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2181/1024) (5195/1048576) (by norm_num) hx8
  have hc8 : (-2673059937/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1315513741/2500000000) := cos_encl2 _ (2181/1024) (isub (-2673059937/5000000000) (-1315513741/2500000000) (imul_py (-165753749/312500000) (-530405487/1000000000) pt81.1 hd8.1 (by norm_num)) (imul_px (-20999953/5000000000) (20999953/5000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8451017591/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8503678441/10000000000) := sin_encl2 _ (2181/1024) (iadd (8451017591/10000000000) (8503678441/10000000000) (imul_nn (1695459199/2000000000) (8477400037/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-6569601/2500000000) (6569601/2500000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1890139573/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1830436999/10000000000) := imul_px (-1890139573/10000000000) (-1830436999/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1469868273/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1503252781/5000000000) := imul_nn (1469868273/5000000000) (1503252781/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (13604309629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6970824443/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14615796313/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29646487673/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (588589/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (591315/262144) := imul_nn (588589/262144) (591315/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4609/2048) (1363/262144) (by norm_num) hx9
  have hc9 : (-6325974101/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-780626283/1250000000) := cos_encl2 _ (4609/2048) (isub (-6325974101/10000000000) (-780626283/1250000000) (imul_py (-785691833/1250000000) (-6285449701/10000000000) pt82.1 hd9.1 (by norm_num)) (imul_px (-40439437/10000000000) (40439437/10000000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3872438721/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7810345001/10000000000) := sin_encl2 _ (4609/2048) (iadd (3872438721/5000000000) (7810345001/10000000000) (imul_nn (1555511731/2000000000) (1944415947/2500000000) pt82.2 hd9.1 (by norm_num)) (imul_nx (-32681213/10000000000) (32681213/10000000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-13179119/62500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1023120293/5000000000) := imul_px (-13179119/62500000) (-1023120293/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2537687191/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (325431197/1250000000) := imul_nn (2537687191/10000000000) (325431197/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (11495650589/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (118954083/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31769279817/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32249937249/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2467251/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2478669/1048576) := imul_nn (2467251/1048576) (2478669/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2415/1024) (5709/1048576) (by norm_num) hx10
  have hc10 : (-3562524281/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-440507261/625000000) := cos_encl2 _ (2415/1024) (isub (-3562524281/5000000000) (-440507261/625000000) (imul_py (-7086634887/10000000000) (-7086529851/10000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-1536547/400000000) (1536547/400000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1754194611/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1773512441/2500000000) := sin_encl2 _ (2415/1024) (iadd (1754194611/2500000000) (1773512441/2500000000) (imul_nn (7055361817/10000000000) (7055466391/10000000000) pt83.2 hd10.1 (by norm_num)) (imul_nx (-38583373/10000000000) (38583373/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2253139237/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-437814669/2000000000) := imul_px (-2253139237/10000000000) (-437814669/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (544835041/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2243336551/10000000000) := imul_nn (544835041/2500000000) (2243336551/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1155313919/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1941266991/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33948619981/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (172466369/50000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp37 rp38 h1 h2
  have hx11 : (2569377/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2581343/1048576) := imul_nn (2569377/1048576) (2581343/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2515/1024) (5983/1048576) (by norm_num) hx11
  have hc11 : (-388845441/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3852268371/5000000000) := cos_encl2 _ (2515/1024) (isub (-388845441/500000000) (-3852268371/5000000000) (imul_py (-1548157157/2000000000) (-7740659777/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-7224607/2000000000) (7224607/2000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6286624619/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6375062947/10000000000) := sin_encl2 _ (2515/1024) (iadd (6286624619/10000000000) (6375062947/10000000000) (imul_nn (3165396127/5000000000) (395680957/625000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-8833527/2000000000) (8833527/2000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-146551699/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2279890803/10000000000) := imul_px (-146551699/625000000) (-2279890803/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (93015441/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1922154579/10000000000) := imul_nn (93015441/500000000) (1922154579/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (862210521/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (928305519/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35808928801/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36415428379/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-928305519/2500000000) (-1697476963/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18296124559/5000000000) (9345678299/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-1612068689/625000000) (-25078798833/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (3542964009/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8908960437/10000000000) := iadd (3542964009/5000000000) (8908960437/10000000000) (iadd (16439513521/5000000000) (3398775927/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7048571009/10000000000) (304948363/400000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1820771419/1000000000) (-2203088393/1250000000) hM hI11 (by norm_num)
  have f3 := icmul (1023169851/500000000) (21143700369/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (441197223/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1073605249/2000000000) := isub (441197223/1250000000) (1073605249/2000000000) (isub (24673278153/10000000000) (5166284653/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3542964009/5000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (441197223/1250000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (1/2) (65/128) (657/640) (5058523/16777216) (3542964009/5000000000) (441197223/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (657/640) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (657/640) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (746123/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (749941/1048576) := imul_nn (746123/1048576) (749941/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1461/2048) (1909/1048576) (by norm_num) hx2
  have hc2 : (754962449/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1514692859/2000000000) := cos_encl2 _ (1461/2048) (isub (754962449/1000000000) (1514692859/2000000000) (imul_nn (3780769063/5000000000) (7561550659/10000000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-2978409/2500000000) (2978409/2500000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3265073827/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3278845539/5000000000) := sin_encl2 _ (1461/2048) (iadd (3265073827/5000000000) (3278845539/5000000000) (imul_nn (6543913943/10000000000) (6543924789/10000000000) pt85.2 hd2.1 (by norm_num)) (imul_px (-13766289/10000000000) (13766289/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5309559099/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5355249223/10000000000) := imul_nn (5309559099/10000000000) (5355249223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4592573437/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1159247231/2500000000) := imul_nn (4592573437/10000000000) (1159247231/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15309559099/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15355249223/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4592573437/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1159247231/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1182577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1187983/1048576) := imul_nn (1182577/1048576) (1187983/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2315/2048) (2703/1048576) (by norm_num) hx3
  have hc3 : (4239909551/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4286559421/10000000000) := cos_encl2 _ (2315/2048) (isub (4239909551/10000000000) (4286559421/10000000000) (imul_nn (4263227403/10000000000) (4263241569/10000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-5829463/2500000000) (5829463/2500000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (564667801/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4528347143/5000000000) := sin_encl2 _ (2315/2048) (iadd (564667801/625000000) (4528347143/5000000000) (imul_nn (9045674523/10000000000) (9045704579/10000000000) pt86.2 hd3.1 (by norm_num)) (imul_px (-10989707/10000000000) (10989707/10000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2426992097/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1237423479/5000000000) := imul_nn (2426992097/10000000000) (1237423479/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5171598211/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (522888641/1000000000) := imul_nn (5171598211/10000000000) (522888641/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4434137799/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17830096181/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (76282591/78125000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4932937667/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (746021/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (749531/524288) := imul_nn (746021/524288) (749531/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2921/2048) (1755/524288) (by norm_num) hx4
  have hc4 : (43972147/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (58934669/400000000) := cos_encl2 _ (2921/2048) (isub (43972147/312500000) (58934669/400000000) (imul_nn (1440233679/10000000000) (5760967/40000000) pt87.1 hd4.1 (by norm_num)) (imul_px (-1324999/400000000) (1324999/400000000) pt87.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1236358149/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9900562757/10000000000) := sin_encl2 _ (2921/2048) (iadd (1236358149/1250000000) (9900562757/10000000000) (imul_nn (9895686253/10000000000) (38655241/39062500) pt87.2 hd4.1 (by norm_num)) (imul_px (-4821061/10000000000) (4821061/10000000000) pt87.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (695975503/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (736683539/10000000000) := imul_nn (695975503/10000000000) (736683539/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4892159267/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4950282559/10000000000) := imul_nn (4892159267/10000000000) (4950282559/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18432526699/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (464169493/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2931266183/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14816157893/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1732027/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740357/1048576) := imul_nn (1732027/1048576) (1740357/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3391/2048) (4165/1048576) (by norm_num) hx5
  have hc5 : (-177641849/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-809048053/10000000000) := cos_encl2 _ (3391/2048) (isub (-177641849/2000000000) (-809048053/10000000000) (imul_py (-848631997/10000000000) (-848625301/10000000000) pt88.1 hd5.1 (by norm_num)) (imul_px (-1236789/312500000) (1236789/312500000) pt88.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4980238353/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9967296933/10000000000) := sin_encl2 _ (3391/2048) (iadd (4980238353/5000000000) (9967296933/10000000000) (imul_nn (4981923759/5000000000) (9963926121/10000000000) pt88.2 hd5.1 (by norm_num)) (imul_nx (-842703/2500000000) (842703/2500000000) pt88.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-79443881/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-357296279/10000000000) := imul_px (-79443881/2000000000) (-357296279/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4398800859/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1114378107/2500000000) := imul_nn (4398800859/10000000000) (1114378107/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (9017653647/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18209483441/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9527565887/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19273670321/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1928701/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937923/1048576) := imul_nn (1928701/1048576) (1937923/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (59/32) (4611/1048576) (by norm_num) hx6
  have hc6 : (-684528823/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-265339731/1000000000) := cos_encl2 _ (59/32) (isub (-684528823/2500000000) (-265339731/1000000000) (imul_py (-1347884667/5000000000) (-673935817/2500000000) pt89.1 hd6.1 (by norm_num)) (imul_px (-21172979/5000000000) (21172979/5000000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9617841097/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2410410729/2500000000) := sin_encl2 _ (59/32) (iadd (9617841097/10000000000) (2410410729/2500000000) (imul_nn (9629695453/10000000000) (120372357/125000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-2963589/2500000000) (2963589/2500000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-223566251/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1068186719/10000000000) := imul_px (-223566251/2000000000) (-1068186719/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (774377067/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3936185531/10000000000) := imul_nn (774377067/2000000000) (3936185531/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16917476039/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8570648361/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22927017109/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5802463963/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2094201/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104199/1048576) := imul_nn (2094201/1048576) (2104199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1025/512) (4999/1048576) (by norm_num) hx7
  have hc7 : (-422253131/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4135861461/10000000000) := cos_encl2 _ (1025/512) (isub (-422253131/1000000000) (-4135861461/10000000000) (imul_py (-4179220133/10000000000) (-2089586319/5000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-43311177/10000000000) (43311177/10000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9064801731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (17782721/19531250) := sin_encl2 _ (1025/512) (iadd (9064801731/10000000000) (17782721/19531250) (imul_nn (454236291/500000000) (9084829063/10000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-19924089/10000000000) (19924089/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-63838697/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1539623323/10000000000) := imul_px (-63838697/400000000) (-1539623323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (337447961/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (107539829/312500000) := imul_nn (337447961/1000000000) (107539829/312500000) hp7 hs7 (by norm_num)
  have hS7 : (7660754307/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15601673399/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26301496719/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1332556519/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1119185/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1124399/524288) := imul_nn (1119185/524288) (1124399/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2191/1024) (2607/524288) (by norm_num) hx8
  have hc8 : (-542854679/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5344692303/10000000000) := cos_encl2 _ (2191/1024) (isub (-542854679/1000000000) (-5344692303/10000000000) (imul_py (-1346663211/2500000000) (-5386586249/10000000000) pt91.1 hd8.1 (by norm_num)) (imul_px (-20946973/5000000000) (20946973/5000000000) pt91.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8398309519/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (66031121/78125000) := sin_encl2 _ (2191/1024) (iadd (8398309519/10000000000) (66031121/78125000) (imul_nn (1053136803/1250000000) (8425198583/10000000000) pt91.2 hd8.1 (by norm_num)) (imul_nx (-5356981/2000000000) (5356981/2000000000) pt91.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-19192819/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1859182887/10000000000) := imul_px (-19192819/100000000) (-1859182887/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (292140173/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (747057157/2500000000) := imul_nn (292140173/1000000000) (747057157/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (6701113357/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (858905657/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29222898449/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (926229969/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2365155/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2375965/1048576) := imul_nn (2365155/1048576) (2375965/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2315/1024) (5405/1048576) (by norm_num) hx9
  have hc9 : (-1280942153/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6325113207/10000000000) := cos_encl2 _ (2315/1024) (isub (-1280942153/2000000000) (-6325113207/10000000000) (imul_py (-3182477133/5000000000) (-3182434853/5000000000) pt92.1 hd9.1 (by norm_num)) (imul_px (-39756499/10000000000) (39756499/10000000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1535978687/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7745613611/10000000000) := sin_encl2 _ (2315/1024) (iadd (1535978687/2000000000) (7745613611/10000000000) (imul_nn (771270229/1000000000) (1928201189/2500000000) pt92.2 hd9.1 (by norm_num)) (imul_nx (-6561771/2000000000) (6561771/2000000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2134904607/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2072487123/10000000000) := imul_px (-2134904607/10000000000) (-2072487123/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1258197263/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (516374487/2000000000) := imul_nn (1258197263/5000000000) (516374487/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (11267322107/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11670003389/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1269571719/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32221231443/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2478561/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2489887/1048576) := imul_nn (2478561/1048576) (2489887/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1213/512) (5663/1048576) (by norm_num) hx10
  have hc10 : (-1439941307/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-712422041/1000000000) := cos_encl2 _ (1213/512) (isub (-1439941307/2000000000) (-712422041/1000000000) (imul_py (-7162015697/10000000000) (-447619453/625000000) pt93.1 hd10.1 (by norm_num)) (imul_px (-18845419/5000000000) (18845419/5000000000) pt93.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6940153443/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1754403603/2500000000) := sin_encl2 _ (1213/512) (iadd (6940153443/10000000000) (1754403603/2500000000) (imul_nn (3489416519/5000000000) (6978934817/10000000000) pt93.2 hd10.1 (by norm_num)) (imul_nx (-7735919/2000000000) (7735919/2000000000) pt93.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-569187043/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-553177637/2500000000) := imul_px (-569187043/2500000000) (-553177637/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (67360663/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (55479139/250000000) := imul_nn (67360663/312500000) (55479139/250000000) hp10 hs10 (by norm_num)
  have hS10 : (1798114787/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9457292841/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33894834191/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34440397003/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp37 rp38 h1 h2
  have hx11 : (2581163/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2593109/1048576) := imul_nn (2581163/1048576) (2593109/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5053/2048) (5973/1048576) (by norm_num) hx11
  have hc11 : (-7846960271/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-242990723/312500000) := cos_encl2 _ (5053/2048) (isub (-7846960271/10000000000) (-242990723/312500000) (imul_py (-781139507/1000000000) (-7811268337/10000000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-35565201/10000000000) (35565201/10000000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6198967933/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6288061277/10000000000) := sin_encl2 _ (5053/2048) (iadd (6198967933/10000000000) (6288061277/10000000000) (imul_nn (6243463957/10000000000) (6243565253/10000000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-5562003/1250000000) (5562003/1250000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2365948499/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2300950033/10000000000) := imul_px (-2365948499/10000000000) (-2300950033/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1834369859/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (947961289/5000000000) := imul_nn (1834369859/10000000000) (947961289/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1656156359/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (894542851/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (714584081/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36336319581/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp96 rp97 h1 h2
  have hx12 : (2674625/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2687039/1048576) := imul_nn (2674625/1048576) (2687039/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1309/512) (6207/1048576) (by norm_num) hx12
  have hc12 : (-8370070583/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8304554841/10000000000) := cos_encl2 _ (1309/512) (isub (-8370070583/10000000000) (-8304554841/10000000000) (imul_py (-2084346437/2500000000) (-2084309919/2500000000) pt95.1 hd12.1 (by norm_num)) (imul_px (-6536967/2000000000) (6536967/2000000000) pt95.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5472144341/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5570946667/10000000000) := sin_encl2 _ (1309/512) (iadd (5472144341/10000000000) (5570946667/10000000000) (imul_nn (2760748567/5000000000) (2760796937/5000000000) pt95.2 hd12.1 (by norm_num)) (imul_nx (-49352793/10000000000) (49352793/10000000000) pt95.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1208116353/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-58780649/250000000) := imul_px (-1208116353/5000000000) (-58780649/250000000) hp12 hc12 (by norm_num)
  have hi12 : (774650061/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1608194747/10000000000) := imul_nn (774650061/5000000000) (1608194747/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (420839273/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (300319803/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9319626043/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4743064291/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-300319803/1250000000) (-258914787/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38268714439/10000000000) (39130280401/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3624349059/1250000000) (-176341947/62500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6871363543/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (1768850117/2000000000) := iadd (6871363543/10000000000) (1768850117/2000000000) (iadd (7173231203/2000000000) (7411792421/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4320178161/10000000000) (19821107/40000000) hT hS12 (by norm_num)
  have f2 := imul_py (-4743064291/2500000000) (-4587003443/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (2323950183/1250000000) (4824584241/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3369854969/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (106718649/200000000) := isub (3369854969/10000000000) (106718649/200000000) (isub (22668191933/10000000000) (11963766957/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6871363543/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3369854969/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (1/2) (65/128) (33/32) (151349/524288) (6871363543/10000000000) (3369854969/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (327/320) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (327/320) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (742437/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (749531/1048576) := imul_nn (742437/1048576) (749531/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1457/2048) (3547/1048576) (by norm_num) hx2
  have hc2 : (3776093987/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3798201677/5000000000) := cos_encl2 _ (1457/2048) (isub (3776093987/5000000000) (3798201677/5000000000) (imul_nn (1893568499/2500000000) (1893579333/2500000000) pt98.1 hd2.1 (by norm_num)) (imul_px (-11043011/5000000000) (11043011/5000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6503484793/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (819345647/1250000000) := sin_encl2 _ (1457/2048) (iadd (6503484793/10000000000) (819345647/1250000000) (imul_nn (3264553153/5000000000) (6529143663/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_px (-25621513/10000000000) (25621513/10000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1320669449/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (534246037/1000000000) := imul_nn (1320669449/2500000000) (534246037/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4549120709/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1152472149/2500000000) := imul_nn (4549120709/10000000000) (1152472149/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3820669449/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1534246037/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4549120709/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1152472149/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3 : (588589/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594131/524288) := imul_nn (588589/524288) (594131/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1155/1024) (2771/524288) (by norm_num) hx3
  have hc3 : (4237499451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4333066857/10000000000) := cos_encl2 _ (1155/1024) (isub (4237499451/10000000000) (4333066857/10000000000) (imul_nn (4285253227/10000000000) (4285313081/10000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-2984611/625000000) (2984611/625000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9012494123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4528959167/5000000000) := sin_encl2 _ (1155/1024) (iadd (9012494123/10000000000) (4528959167/5000000000) (imul_nn (903514313/1000000000) (9035269327/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_px (-22649007/10000000000) (22649007/10000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (480976541/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1240159061/5000000000) := imul_nn (480976541/2000000000) (1240159061/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5114806857/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5184900149/10000000000) := imul_nn (5114806857/10000000000) (5184900149/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17687560501/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4455694623/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4831963783/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1958957749/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (1485433/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1499527/1048576) := imul_nn (1485433/1048576) (1499527/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2915/2048) (7047/1048576) (by norm_num) hx4
  have hc4 : (701358831/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1535703073/10000000000) := cos_encl2 _ (2915/2048) (isub (701358831/5000000000) (1535703073/10000000000) (imul_nn (1469193777/10000000000) (734613479/5000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-13295223/2000000000) (13295223/2000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4940691197/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901353779/10000000000) := sin_encl2 _ (2915/2048) (iadd (4940691197/5000000000) (9901353779/10000000000) (imul_nn (9891256397/10000000000) (309108743/312500000) pt100.2 hd4.1 (by norm_num)) (imul_px (-9874003/10000000000) (9874003/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (343164977/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (759580523/10000000000) := imul_nn (343164977/5000000000) (759580523/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2417410471/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4897350019/10000000000) := imul_nn (2417410471/5000000000) (4897350019/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3674778091/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3716471803/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3624687127/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3673034691/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (862267/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870341/524288) := imul_nn (862267/524288) (870341/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (423/256) (4037/524288) (by norm_num) hx5
  have hc5 : (-891314501/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-368901393/5000000000) := cos_encl2 _ (423/256) (isub (-891314501/10000000000) (-368901393/5000000000) (imul_py (-407285359/5000000000) (-814546569/10000000000) pt101.1 hd5.1 (by norm_num)) (imul_px (-76743783/10000000000) (76743783/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9960200879/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9973040679/10000000000) := sin_encl2 _ (423/256) (iadd (9960200879/10000000000) (9973040679/10000000000) (imul_nn (9966473047/10000000000) (9966768511/10000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-784021/1250000000) (784021/1250000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-39362751/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-80440313/2500000000) := imul_px (-39362751/1000000000) (-80440313/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4343717279/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4404352403/10000000000) := imul_nn (4343717279/10000000000) (4404352403/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3596052589/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18260597763/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18842465787/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19096491167/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6 : (959947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (968757/524288) := imul_nn (959947/524288) (968757/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3767/2048) (4405/524288) (by norm_num) hx6
  have hc6 : (-109377281/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-514464877/2000000000) := cos_encl2 _ (3767/2048) (isub (-109377281/400000000) (-514464877/2000000000) (imul_py (-2653425033/10000000000) (-2653331377/10000000000) pt102.1 hd6.1 (by norm_num)) (imul_px (-5062937/625000000) (5062937/625000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4809454069/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1932767183/2000000000) := sin_encl2 _ (3767/2048) (iadd (4809454069/5000000000) (1932767183/2000000000) (imul_nn (9641201873/10000000000) (482077109/500000000) pt102.2 hd6.1 (by norm_num)) (imul_nx (-4458747/2000000000) (4458747/2000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-550404971/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1021154249/10000000000) := imul_px (-550404971/5000000000) (-1021154249/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (190924383/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3890404499/10000000000) := imul_nn (190924383/500000000) (3890404499/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16879453003/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8619721757/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22660953447/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11493447833/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2084985/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104199/1048576) := imul_nn (2084985/1048576) (2104199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4091/2048) (9607/1048576) (by norm_num) hx7
  have hc7 : (-2111329273/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4055680409/10000000000) := cos_encl2 _ (4091/2048) (isub (-2111329273/5000000000) (-4055680409/10000000000) (imul_py (-2069628171/5000000000) (-4139082613/10000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-20850551/2500000000) (20850551/2500000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1133100159/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9141030651/10000000000) := sin_encl2 _ (4091/2048) (iadd (1133100159/1250000000) (9141030651/10000000000) (imul_nn (9102724929/10000000000) (4551553497/5000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-37923657/10000000000) (37923657/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-98245989/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-743498153/5000000000) := imul_px (-98245989/625000000) (-743498153/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3323567109/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (850714863/2500000000) := imul_nn (3323567109/10000000000) (850714863/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (15307517179/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1969055901/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6496130139/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13194877559/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8 : (2228149/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2248779/1048576) := imul_nn (2228149/1048576) (2248779/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1093/512) (10315/1048576) (by norm_num) hx8
  have hc8 : (-5428587823/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5262053793/10000000000) := cos_encl2 _ (1093/512) (isub (-5428587823/10000000000) (-5262053793/10000000000) (imul_py (-334090633/625000000) (-83518617/156250000) pt104.1 hd8.1 (by norm_num)) (imul_px (-16627539/2000000000) (16627539/2000000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8398407139/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1062998007/1250000000) := sin_encl2 _ (1093/512) (iadd (8398407139/10000000000) (1062998007/1250000000) (imul_nn (8450991137/10000000000) (4225700029/5000000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-26291999/5000000000) (26291999/5000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-94418403/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-450235091/2500000000) := imul_px (-94418403/500000000) (-450235091/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2874358759/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (147908189/500000000) := imul_nn (2874358759/10000000000) (147908189/500000000) hp8 hs8 (by norm_num)
  have hS8 : (13419149119/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3487876711/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5771775863/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14673959449/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9 : (588475/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (593989/262144) := imul_nn (588475/262144) (593989/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4619/2048) (2757/262144) (by norm_num) hx9
  have hc9 : (-6404911329/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1560402967/2500000000) := cos_encl2 _ (4619/2048) (isub (-6404911329/10000000000) (-1560402967/2500000000) (imul_py (-3161718229/5000000000) (-6323086739/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_px (-81474871/10000000000) (81474871/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679947321/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7813384449/10000000000) := sin_encl2 _ (4619/2048) (iadd (7679947321/10000000000) (7813384449/10000000000) (imul_nn (484153229/625000000) (3873440053/5000000000) pt105.2 hd9.1 (by norm_num)) (imul_nx (-66504343/10000000000) (66504343/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-524658923/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-5025801/25000000) := imul_px (-524658923/2500000000) (-5025801/25000000) hp9 hc9 (by norm_num)
  have hi9 : (618396141/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (640034133/2500000000) := imul_nn (618396141/2500000000) (640034133/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (11320513427/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2985296611/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31332463879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3190805543/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2467251/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2489933/1048576) := imul_nn (2467251/1048576) (2489933/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4841/2048) (11341/1048576) (by norm_num) hx10
  have hc10 : (-720032453/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7048114883/10000000000) := cos_encl2 _ (4841/2048) (isub (-720032453/1000000000) (-7048114883/10000000000) (imul_py (-7124428057/10000000000) (-1781002839/2500000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-75896473/10000000000) (75896473/10000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3469918139/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7094356933/10000000000) := sin_encl2 _ (4841/2048) (iadd (3469918139/5000000000) (7094356933/10000000000) (imul_nn (1754222847/2500000000) (7017301823/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_nx (-7705511/1000000000) (7705511/1000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1118174931/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1075023019/5000000000) := imul_px (-1118174931/5000000000) (-1075023019/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (529253841/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (220343737/1000000000) := imul_nn (529253841/2500000000) (220343737/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1816832713/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4895570203/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33449479243/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (21319683/6250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11 : (1284517/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1296475/524288) := imul_nn (1284517/524288) (1296475/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5041/2048) (5979/524288) (by norm_num) hx11
  have hc11 : (-7846400387/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7702449651/10000000000) := cos_encl2 _ (5041/2048) (isub (-7846400387/10000000000) (-7702449651/10000000000) (imul_py (-3887338899/5000000000) (-97177153/125000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-71722589/10000000000) (71722589/10000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (248006241/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (797236303/1250000000) := sin_encl2 _ (5041/2048) (iadd (248006241/400000000) (797236303/1250000000) (imul_nn (3144409371/5000000000) (6289227707/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-88662717/10000000000) (88662717/10000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-92874911/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2236972023/10000000000) := imul_px (-92874911/400000000) (-2236972023/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1800670721/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (75492707/400000000) := imul_nn (1800670721/10000000000) (75492707/400000000) hp11 hs11 (by norm_num)
  have hS11 : (676229079/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7554168383/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8812537491/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1439952419/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12 : (2662337/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2687039/1048576) := imul_nn (2662337/1048576) (2687039/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (653/256) (12351/1048576) (by norm_num) hx12
  have hc12 : (-1674100389/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4119350693/5000000000) := cos_encl2 _ (653/256) (isub (-1674100389/2000000000) (-4119350693/5000000000) (imul_py (-8304889723/10000000000) (-1038039201/1250000000) pt108.1 hd12.1 (by norm_num)) (imul_px (-32806111/5000000000) (32806111/5000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1368035591/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5668172577/10000000000) := sin_encl2 _ (653/256) (iadd (1368035591/2500000000) (5668172577/10000000000) (imul_nn (5569964261/10000000000) (139258767/250000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-97821897/10000000000) (97821897/10000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2369899721/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2287734711/10000000000) := imul_px (-2369899721/10000000000) (-2287734711/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (303902507/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (40120057/250000000) := imul_nn (303902507/2000000000) (40120057/250000000) hp12 hs12 (by norm_num)
  have hS12 : (4392391069/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (658304209/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36769662499/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7520722551/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13 : (1374189/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1387027/524288) := imul_nn (1374189/524288) (1387027/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5393/2048) (6419/524288) (by norm_num) hx13
  have hc13 : (-8795357289/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2168882509/2500000000) := cos_encl2 _ (5393/2048) (isub (-8795357289/10000000000) (-2168882509/2500000000) (imul_py (-8735771031/10000000000) (-4367558147/5000000000) pt109.1 hd13.1 (by norm_num)) (imul_px (-29793129/5000000000) (29793129/5000000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (951907717/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (310863261/625000000) := sin_encl2 _ (5393/2048) (iadd (951907717/2000000000) (310863261/625000000) (imul_nn (4866492997/10000000000) (1216714441/2500000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-26738603/2500000000) (26738603/2500000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1195499459/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-288954013/1250000000) := imul_px (-1195499459/5000000000) (-288954013/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (1238476/9765625) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (676060059/5000000000) := imul_nn (1238476/9765625) (676060059/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (2001392151/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (92337549/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (38037861923/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38955732873/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14 : (2827423/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2853729/1048576) := imul_nn (2827423/1048576) (2853729/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1387/512) (13153/1048576) (by norm_num) hx14
  have hc14 : (-570708849/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9025451049/10000000000) := cos_encl2 _ (1387/512) (isub (-570708849/625000000) (-9025451049/10000000000) (imul_py (-9078753439/10000000000) (-4539019597/5000000000) pt110.1 hd14.1 (by norm_num)) (imul_px (-10517629/2000000000) (10517629/2000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1019547847/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (215314157/500000000) := sin_encl2 _ (1387/512) (iadd (1019547847/2500000000) (215314157/500000000) (imul_nn (4192072351/10000000000) (4192402177/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_nx (-113880963/10000000000) (113880963/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-597663431/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-578677309/2500000000) := imul_px (-597663431/2500000000) (-578677309/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (32684749/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1127417229/10000000000) := imul_nn (32684749/312500000) (1127417229/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-389261573/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (160023083/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (39083773891/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (20041575051/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp114 rp115 h1 h2
  have hx15 : (1450649/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1464167/524288) := imul_nn (1450649/524288) (1464167/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5693/2048) (6759/524288) (by norm_num) hx15
  have hc15 : (-4699108997/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-372247041/400000000) := cos_encl2 _ (5693/2048) (isub (-4699108997/5000000000) (-372247041/400000000) (imul_py (-1870517121/2000000000) (-4675904207/5000000000) pt113.1 hd15.1 (by norm_num)) (imul_px (-45632389/10000000000) (45632389/10000000000) pt113.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (21367421/62500000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (3660224257/10000000000) := sin_encl2 _ (5693/2048) (iadd (21367421/62500000) (3660224257/10000000000) (imul_nn (3539358737/10000000000) (44245661/125000000) pt113.2 hd15.1 (by norm_num)) (imul_nx (-120571377/10000000000) (120571377/10000000000) pt113.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-37122049/156250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-23032919/100000000) := imul_px (-37122049/156250000) (-23032919/100000000) hp15 hc15 (by norm_num)
  have hi15 : (84615477/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (925281959/10000000000) := imul_nn (84615477/1000000000) (925281959/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2765072709/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-103949973/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (39929928661/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (41008432061/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp117 rp118 h1 h2
  have hx16 : (2970773/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2998123/1048576) := imul_nn (2970773/1048576) (2998123/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (5829/2048) (13675/1048576) (by norm_num) hx16
  have hc16 : (-60030131/62500000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4764036803/5000000000) := cos_encl2 _ (5829/2048) (isub (-60030131/62500000) (-4764036803/5000000000) (imul_py (-2391713517/2500000000) (-4783020249/5000000000) pt116.1 hd16.1 (by norm_num)) (imul_px (-9491723/2500000000) (9491723/2500000000) pt116.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (557244749/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3036003503/10000000000) := sin_encl2 _ (5829/2048) (iadd (557244749/2000000000) (3036003503/10000000000) (imul_nn (2910989837/10000000000) (2911237411/10000000000) pt116.2 hd16.1 (by norm_num)) (imul_nx (-31191523/2500000000) (31191523/2500000000) pt116.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-293719209/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1140513673/5000000000) := imul_px (-293719209/1250000000) (-1140513673/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1302781/19531250) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (371368733/5000000000) := imul_nn (1302781/19531250) (371368733/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5114826381/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1972113457/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (40596952533/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (41751169527/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp120 rp121 h1 h2
  have hx17 : (1517913/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1532071/524288) := imul_nn (1517913/524288) (1532071/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (5957/2048) (7079/524288) (by norm_num) hx17
  have hc17 : (-2440292969/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9697958777/10000000000) := cos_encl2 _ (5957/2048) (isub (-2440292969/2500000000) (-9697958777/10000000000) (imul_py (-973000879/1000000000) (-9729121863/10000000000) pt119.1 hd17.1 (by norm_num)) (imul_px (-15581543/5000000000) (15581543/5000000000) pt119.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (2176427931/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (609847457/2500000000) := sin_encl2 _ (5957/2048) (iadd (2176427931/10000000000) (609847457/2500000000) (imul_nn (2307803687/10000000000) (288501759/1250000000) pt119.2 hd17.1 (by norm_num)) (imul_nx (-32843939/2500000000) (32843939/2500000000) pt119.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1157803671/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2250244873/10000000000) := imul_px (-1157803671/5000000000) (-2250244873/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (63125343/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (578687587/10000000000) := imul_nn (63125343/1250000000) (578687587/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7430433723/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6194471787/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (41101955277/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (21164928557/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp123 rp124 h1 h2
  have hx18 : (193567/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (195361/65536) := imul_nn (193567/65536) (195361/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6077/2048) (897/65536) (by norm_num) hx18
  have hc18 : (-2468051451/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2455952291/2500000000) := cos_encl2 _ (6077/2048) (isub (-2468051451/2500000000) (-2455952291/2500000000) (imul_py (-2462117183/2500000000) (-2461886559/2500000000) pt122.1 hd18.1 (by norm_num)) (imul_px (-1483567/625000000) (1483567/625000000) pt122.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (199912743/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (467264753/2500000000) := sin_encl2 _ (6077/2048) (iadd (199912743/1250000000) (467264753/2500000000) (imul_nn (867049627/5000000000) (867130851/5000000000) pt122.2 hd18.1 (by norm_num)) (imul_nx (-13479731/1000000000) (13479731/1000000000) pt122.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1137473889/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2213246373/10000000000) := imul_px (-1137473889/5000000000) (-2213246373/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (360313313/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (430705329/10000000000) := imul_nn (360313313/10000000000) (430705329/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9705381501/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-105096477/125000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4146226859/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (42760562443/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp126 rp127 h1 h2
  have hx19 : (197163/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (198997/65536) := imul_nn (197163/65536) (198997/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3095/1024) (917/65536) (by norm_num) hx19
  have hc19 : (-77701187/78125000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9911520193/10000000000) := cos_encl2 _ (3095/1024) (isub (-77701187/78125000) (-9911520193/10000000000) (imul_py (-4964561029/5000000000) (-9928150071/10000000000) pt125.1 hd19.1 (by norm_num)) (imul_px (-8314939/5000000000) (8314939/5000000000) pt125.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (1049453529/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (10370567/78125000) := sin_encl2 _ (3095/1024) (iadd (1049453529/10000000000) (10370567/78125000) (imul_nn (1188384879/10000000000) (594250613/5000000000) pt125.2 hd19.1 (by norm_num)) (imul_nx (-2778627/200000000) (2778627/200000000) pt125.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1114912619/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2171614059/10000000000) := imul_px (-1114912619/5000000000) (-2171614059/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (114967633/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (9300273/312500000) := imul_nn (114967633/5000000000) (9300273/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-11935206739/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10579332219/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2605762741/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (43058171179/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp129 rp130 h1 h2
  have hx20 : (1604867/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1619709/524288) := imul_nn (1604867/524288) (1619709/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3149/1024) (7421/524288) (by norm_num) hx20
  have hc20 : (-1248419541/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1245946783/1250000000) := cos_encl2 _ (3149/1024) (isub (-1248419541/1250000000) (-1245946783/1250000000) (imul_py (-9977965063/10000000000) (-9976965529/10000000000) pt128.1 hd20.1 (by norm_num)) (imul_px (-1878253/2000000000) (1878253/2000000000) pt128.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (522186737/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (804718103/10000000000) := sin_encl2 _ (3149/1024) (iadd (522186737/10000000000) (804718103/10000000000) (imul_nn (663419187/10000000000) (663485653/10000000000) pt128.2 hd20.1 (by norm_num)) (imul_nx (-2824649/200000000) (2824649/200000000) pt128.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1090791061/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-212689267/1000000000) := imul_px (-1090791061/5000000000) (-212689267/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (111424817/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (175778111/10000000000) := imul_nn (111424817/10000000000) (175778111/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-14116788861/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-12706224889/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (41803628673/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4323394929/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (76932221/125000000) (3474053509/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (854361661/200000000) (22292505103/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-1090791061/250000000) (-212689267/50000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (524101829/1000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (562203989/625000000) := iadd (524101829/1000000000) (562203989/625000000) (iadd (4887266073/1000000000) (6441639653/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14557938513/10000000000) (-6492086779/5000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-21279209417/10000000000) (-10124316319/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (111424817/500000000) (175778111/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (435026381/2000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (6066539519/10000000000) := isub (435026381/2000000000) (6066539519/10000000000) (isub (45525553/80000000) (8295035859/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (524101829/1000000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (435026381/2000000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (65/128) (33/64) (33/32) (3664721/16777216) (524101829/1000000000) (435026381/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (81/80) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  rcases le_total t (327/320) with g1 | g1
  · 
    rcases le_total σ (65/128) with g2 | g2
    · 
      rcases le_total t (651/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (65/128) with g4 | g4
    · 
      rcases le_total t (657/640) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (81/80) ≤ |s.im| → |s.im| ≤ (33/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c28
end EM

#print axioms EM.RB_T120_c28.zeta_ne_zero_rect
