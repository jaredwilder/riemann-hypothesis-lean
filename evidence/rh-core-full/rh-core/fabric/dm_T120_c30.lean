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

namespace RB_T120_c30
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

theorem pt0 : ((377117329/500000000) ≤ Real.cos (1467/2048) ∧ Real.cos (1467/2048) ≤ (7542346581/10000000000)) ∧ ((6566049653/10000000000) ≤ Real.sin (1467/2048) ∧ Real.sin (1467/2048) ≤ (3283024827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((210729749/500000000) ≤ Real.cos (1163/1024) ∧ Real.cos (1163/1024) ≤ (4214594981/10000000000)) ∧ ((9068472261/10000000000) ≤ Real.sin (1163/1024) ∧ Real.sin (1163/1024) ≤ (4534236131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1372561953/10000000000) ≤ Real.cos (2935/2048) ∧ Real.cos (2935/2048) ≤ (686280977/5000000000)) ∧ ((309542369/312500000) ≤ Real.sin (2935/2048) ∧ Real.sin (2935/2048) ≤ (9905355809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-5790303/62500000) ≤ Real.cos (3407/2048) ∧ Real.cos (3407/2048) ≤ (-926448479/10000000000)) ∧ ((9956992177/10000000000) ≤ Real.sin (3407/2048) ∧ Real.sin (3407/2048) ≤ (4978496089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1065830539/2500000000) ≤ Real.cos (4119/2048) ∧ Real.cos (4119/2048) ≤ (-852664431/2000000000)) ∧ ((9045666597/10000000000) ≤ Real.sin (4119/2048) ∧ Real.sin (4119/2048) ≤ (4522833299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1367168003/2500000000) ≤ Real.cos (2201/1024) ∧ Real.cos (2201/1024) ≤ (-5468672011/10000000000)) ∧ ((2093048411/2500000000) ≤ Real.sin (2201/1024) ∧ Real.sin (2201/1024) ≤ (1674438729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3221852323/5000000000) ≤ Real.cos (4651/2048) ∧ Real.cos (4651/2048) ≤ (-1288740929/2000000000)) ∧ ((3823567393/5000000000) ≤ Real.sin (4651/2048) ∧ Real.sin (4651/2048) ≤ (7647134787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-904571257/1250000000) ≤ Real.cos (2437/1024) ∧ Real.cos (2437/1024) ≤ (-1447314011/2000000000)) ∧ ((3450798959/5000000000) ≤ Real.sin (2437/1024) ∧ Real.sin (2437/1024) ≤ (6901597919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3940509583/5000000000) ≤ Real.cos (1269/512) ∧ Real.cos (1269/512) ≤ (-1576203833/2000000000)) ∧ ((3077723871/5000000000) ≤ Real.sin (1269/512) ∧ Real.sin (1269/512) ≤ (6155447743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8401517969/10000000000) ≤ Real.cos (1315/512) ∧ Real.cos (1315/512) ≤ (-525094873/625000000)) ∧ ((5423513237/10000000000) ≤ Real.sin (1315/512) ∧ Real.sin (1315/512) ≤ (2711756619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-440998363/500000000) ≤ Real.cos (5429/2048) ∧ Real.cos (5429/2048) ≤ (-8819967259/10000000000)) ∧ ((4712555309/10000000000) ≤ Real.sin (5429/2048) ∧ Real.sin (5429/2048) ≤ (471255531/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1503972003/2000000000) ≤ Real.cos (737/1024) ∧ Real.cos (737/1024) ≤ (469991251/625000000)) ∧ ((3295895377/5000000000) ≤ Real.sin (737/1024) ∧ Real.sin (737/1024) ≤ (1318358151/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((260641579/625000000) ≤ Real.cos (73/64) ∧ Real.cos (73/64) ≤ (834053053/2000000000)) ∧ ((9088943151/10000000000) ≤ Real.sin (73/64) ∧ Real.sin (73/64) ≤ (568058947/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((1309658929/10000000000) ≤ Real.cos (737/512) ∧ Real.cos (737/512) ≤ (130965893/1000000000)) ∧ ((1239233593/1250000000) ≤ Real.sin (737/512) ∧ Real.sin (737/512) ≤ (1982773749/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-124918771/1250000000) ≤ Real.cos (1711/1024) ∧ Real.cos (1711/1024) ≤ (-999350167/10000000000)) ∧ ((497496983/500000000) ≤ Real.sin (1711/1024) ∧ Real.sin (1711/1024) ≤ (9949939661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-1427630021/5000000000) ≤ Real.cos (1905/1024) ∧ Real.cos (1905/1024) ≤ (-2855260041/10000000000)) ∧ ((479185481/500000000) ≤ Real.sin (1905/1024) ∧ Real.sin (1905/1024) ≤ (9583709621/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-2173528621/5000000000) ≤ Real.cos (2069/1024) ∧ Real.cos (2069/1024) ≤ (-4347057241/10000000000)) ∧ ((4502862793/5000000000) ≤ Real.sin (2069/1024) ∧ Real.sin (2069/1024) ≤ (9005725587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-1387542413/2500000000) ≤ Real.cos (2211/1024) ∧ Real.cos (2211/1024) ≤ (-5550169651/10000000000)) ∧ ((8318390279/10000000000) ≤ Real.sin (2211/1024) ∧ Real.sin (2211/1024) ≤ (207959757/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1630444381/2500000000) ≤ Real.cos (73/32) ∧ Real.cos (73/32) ≤ (-6521777523/10000000000)) ∧ ((473791299/625000000) ≤ Real.sin (73/32) ∧ Real.sin (73/32) ≤ (1516132157/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-7310289363/10000000000) ≤ Real.cos (153/64) ∧ Real.cos (153/64) ≤ (-3655144681/5000000000)) ∧ ((6823464621/10000000000) ≤ Real.sin (153/64) ∧ Real.sin (153/64) ≤ (3411732311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-7949649291/10000000000) ≤ Real.cos (5099/2048) ∧ Real.cos (5099/2048) ≤ (-794964929/1000000000)) ∧ ((3033276947/5000000000) ≤ Real.sin (5099/2048) ∧ Real.sin (5099/2048) ≤ (1213310779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-887683501/1000000000) ≤ Real.cos (2727/1024) ∧ Real.cos (2727/1024) ≤ (-8876835009/10000000000)) ∧ ((4604541259/10000000000) ≤ Real.sin (2727/1024) ∧ Real.sin (2727/1024) ≤ (230227063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-460265603/500000000) ≤ Real.cos (1403/512) ∧ Real.cos (1403/512) ≤ (-9205312059/10000000000)) ∧ ((3906690401/10000000000) ≤ Real.sin (1403/512) ∧ Real.sin (1403/512) ≤ (1953345201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((3748642799/5000000000) ≤ Real.cos (1481/2048) ∧ Real.cos (1481/2048) ≤ (7497285599/10000000000)) ∧ ((3308727423/5000000000) ≤ Real.sin (1481/2048) ∧ Real.sin (1481/2048) ≤ (6617454847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((206069389/500000000) ≤ Real.cos (2347/2048) ∧ Real.cos (2347/2048) ≤ (4121387781/10000000000)) ∧ ((2277802707/2500000000) ≤ Real.sin (2347/2048) ∧ Real.sin (2347/2048) ≤ (9111210829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((38959473/312500000) ≤ Real.cos (2961/2048) ∧ Real.cos (2961/2048) ≤ (1246703137/10000000000)) ∧ ((396879289/400000000) ≤ Real.sin (2961/2048) ∧ Real.sin (2961/2048) ≤ (4960991113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-1077052783/10000000000) ≤ Real.cos (1719/1024) ∧ Real.cos (1719/1024) ≤ (-538526391/5000000000)) ∧ ((994182867/1000000000) ≤ Real.sin (1719/1024) ∧ Real.sin (1719/1024) ≤ (9941828671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-1467356519/5000000000) ≤ Real.cos (3827/2048) ∧ Real.cos (3827/2048) ≤ (-2934713037/10000000000)) ∧ ((597479927/625000000) ≤ Real.sin (3827/2048) ∧ Real.sin (3827/2048) ≤ (9559678833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-4426040209/10000000000) ≤ Real.cos (1039/512) ∧ Real.cos (1039/512) ≤ (-276627513/625000000)) ∧ ((8967171687/10000000000) ≤ Real.sin (1039/512) ∧ Real.sin (1039/512) ≤ (1120896461/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-563113799/1000000000) ≤ Real.cos (2221/1024) ∧ Real.cos (2221/1024) ≤ (-5631137989/10000000000)) ∧ ((516487101/625000000) ≤ Real.sin (2221/1024) ∧ Real.sin (2221/1024) ≤ (8263793617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1649791173/2500000000) ≤ Real.cos (4693/2048) ∧ Real.cos (4693/2048) ≤ (-6599164691/10000000000)) ∧ ((7513389739/10000000000) ≤ Real.sin (4693/2048) ∧ Real.sin (4693/2048) ≤ (375669487/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-738316511/1000000000) ≤ Real.cos (2459/1024) ∧ Real.cos (2459/1024) ≤ (-7383165109/10000000000)) ∧ ((6744543941/10000000000) ≤ Real.sin (2459/1024) ∧ Real.sin (2459/1024) ≤ (3372271971/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-8017276789/10000000000) ≤ Real.cos (2561/1024) ∧ Real.cos (2561/1024) ≤ (-2004319197/2500000000)) ∧ ((149422373/250000000) ≤ Real.sin (2561/1024) ∧ Real.sin (2561/1024) ≤ (5976894921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-8526312483/10000000000) ≤ Real.cos (1327/512) ∧ Real.cos (1327/512) ≤ (-4263156241/5000000000)) ∧ ((2612565571/5000000000) ≤ Real.sin (1327/512) ∧ Real.sin (1327/512) ≤ (5225131143/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-4466190013/5000000000) ≤ Real.cos (5479/2048) ∧ Real.cos (5479/2048) ≤ (-357295201/400000000)) ∧ ((4495841087/10000000000) ≤ Real.sin (5479/2048) ∧ Real.sin (5479/2048) ≤ (70247517/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-4750291131/5000000000) ≤ Real.cos (723/256) ∧ Real.cos (723/256) ≤ (-9500582261/10000000000)) ∧ ((62414539/200000000) ≤ Real.sin (723/256) ∧ Real.sin (723/256) ≤ (3120726951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((7477866377/10000000000) ≤ Real.cos (1487/2048) ∧ Real.cos (1487/2048) ≤ (3738933189/5000000000)) ∧ ((82992389/125000000) ≤ Real.sin (1487/2048) ∧ Real.sin (1487/2048) ≤ (6639391121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((1019212623/2500000000) ≤ Real.cos (2357/2048) ∧ Real.cos (2357/2048) ≤ (4076850493/10000000000)) ∧ ((4565613049/5000000000) ≤ Real.sin (2357/2048) ∧ Real.sin (2357/2048) ≤ (9131226099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((118369711/1000000000) ≤ Real.cos (1487/1024) ∧ Real.cos (1487/1024) ≤ (1183697111/10000000000)) ∧ ((2482423981/2500000000) ≤ Real.sin (1487/1024) ∧ Real.sin (1487/1024) ≤ (397187837/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-1149839371/10000000000) ≤ Real.cos (3453/2048) ∧ Real.cos (3453/2048) ≤ (-114983937/1000000000)) ∧ ((993367351/1000000000) ≤ Real.sin (3453/2048) ∧ Real.sin (3453/2048) ≤ (9933673511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-120558553/400000000) ≤ Real.cos (961/512) ∧ Real.cos (961/512) ≤ (-188372739/625000000)) ∧ ((4767494679/5000000000) ≤ Real.sin (961/512) ∧ Real.sin (961/512) ≤ (9534989359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-4509040079/10000000000) ≤ Real.cos (4175/2048) ∧ Real.cos (4175/2048) ≤ (-2254520039/5000000000)) ∧ ((2231431121/2500000000) ≤ Real.sin (4175/2048) ∧ Real.sin (4175/2048) ≤ (1785144897/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-1142313861/2000000000) ≤ Real.cos (2231/1024) ∧ Real.cos (2231/1024) ≤ (-713946163/1250000000)) ∧ ((8208408863/10000000000) ≤ Real.sin (2231/1024) ∧ Real.sin (2231/1024) ≤ (256512777/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1668964503/2500000000) ≤ Real.cos (2357/1024) ∧ Real.cos (2357/1024) ≤ (-6675858011/10000000000)) ∧ ((7445328723/10000000000) ≤ Real.sin (2357/1024) ∧ Real.sin (2357/1024) ≤ (1861332181/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-7455188887/10000000000) ≤ Real.cos (1235/512) ∧ Real.cos (1235/512) ≤ (-3727594443/5000000000)) ∧ ((833105623/1250000000) ≤ Real.sin (1235/512) ∧ Real.sin (1235/512) ≤ (1332968997/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-2020973283/2500000000) ≤ Real.cos (5145/2048) ∧ Real.cos (5145/2048) ≤ (-8083893131/10000000000)) ∧ ((5886482127/10000000000) ≤ Real.sin (5145/2048) ∧ Real.sin (5145/2048) ≤ (367905133/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-4293478819/5000000000) ≤ Real.cos (1333/512) ∧ Real.cos (1333/512) ≤ (-8586957637/10000000000)) ∧ ((160151779/312500000) ≤ Real.sin (1333/512) ∧ Real.sin (1333/512) ≤ (5124856929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-8984451127/10000000000) ≤ Real.cos (5503/2048) ∧ Real.cos (5503/2048) ≤ (-4492225563/5000000000)) ∧ ((4390858453/10000000000) ≤ Real.sin (5503/2048) ∧ Real.sin (5503/2048) ≤ (2195429227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-2324484377/2500000000) ≤ Real.cos (2831/1024) ∧ Real.cos (2831/1024) ≤ (-9297937507/10000000000)) ∧ ((736161887/2000000000) ≤ Real.sin (2831/1024) ∧ Real.sin (2831/1024) ≤ (920202359/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-9539434203/10000000000) ≤ Real.cos (2905/1024) ∧ Real.cos (2905/1024) ≤ (-4769717101/5000000000)) ∧ ((2999865847/10000000000) ≤ Real.sin (2905/1024) ∧ Real.sin (2905/1024) ≤ (374983231/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-9720918899/10000000000) ≤ Real.cos (5949/2048) ∧ Real.cos (5949/2048) ≤ (-4860459449/5000000000)) ∧ ((586501053/2500000000) ≤ Real.sin (5949/2048) ∧ Real.sin (5949/2048) ≤ (2346004213/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-197003153/200000000) ≤ Real.cos (6079/2048) ∧ Real.cos (6079/2048) ≤ (-9850157649/10000000000)) ∧ ((172464323/1000000000) ≤ Real.sin (6079/2048) ∧ Real.sin (6079/2048) ≤ (1724643231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (33/32) ≤ t) (h4 : t ≤ (663/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (663/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (374635/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (376469/524288) := imul_nn (374635/524288) (376469/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1467/2048) (917/524288) (by norm_num) hx2
  have hc2 : (470678173/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (944228857/1250000000) := cos_encl2 _ (1467/2048) (isub (470678173/625000000) (944228857/1250000000) (imul_nn (7542335043/10000000000) (7542346581/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-459371/400000000) (459371/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (819105969/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6579241511/10000000000) := sin_encl2 _ (1467/2048) (iadd (819105969/1250000000) (6579241511/10000000000) (imul_nn (6566039609/10000000000) (3283024827/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13191857/10000000000) (13191857/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5296355769/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2670683141/5000000000) := imul_nn (5296355769/10000000000) (2670683141/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (230426907/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (930445477/2000000000) := imul_nn (230426907/500000000) (930445477/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15296355769/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7670683141/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (230426907/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (930445477/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1193847/1048576) := imul_nn (1187977/1048576) (1193847/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1163/1024) (2935/1048576) (by norm_num) hx3
  have hc3 : (2094597753/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (847995589/2000000000) := cos_encl2 _ (1163/1024) (isub (2094597753/5000000000) (847995589/2000000000) (imul_nn (421457847/1000000000) (4214594981/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6345741/2500000000) (6345741/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9056639941/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4540134529/5000000000) := sin_encl2 _ (1163/1024) (iadd (9056639941/10000000000) (4540134529/5000000000) (imul_nn (9068436737/10000000000) (4534236131/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2949199/2500000000) (2949199/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1198981283/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2447953123/10000000000) := imul_nn (1198981283/5000000000) (2447953123/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1296041419/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1048499463/2000000000) := imul_nn (1296041419/2500000000) (1048499463/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (3538863667/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3557863881/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1224087977/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (98947247/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1499061/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1506379/1048576) := imul_nn (1499061/1048576) (1506379/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2935/2048) (3659/1048576) (by norm_num) hx4
  have hc4 : (1337988913/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407126637/10000000000) := cos_encl2 _ (2935/2048) (isub (1337988913/10000000000) (1407126637/10000000000) (imul_nn (343138399/2500000000) (686280977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34564683/10000000000) (34564683/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9900505953/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9910145357/10000000000) := sin_encl2 _ (2935/2048) (iadd (9900505953/10000000000) (9910145357/10000000000) (imul_nn (9905295501/10000000000) (9905355809/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1197387/2500000000) (1197387/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (132357579/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (703563487/10000000000) := imul_nn (132357579/2000000000) (703563487/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4896927721/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (247753693/500000000) := imul_nn (4896927721/10000000000) (247753693/500000000) hp4 hs4 (by norm_num)
  have hS4 : (1835610623/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4623220723/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14689631537/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (92811241/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (435089/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (437103/262144) := imul_nn (435089/262144) (437103/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3407/2048) (1007/262144) (by norm_num) hx5
  have hc5 : (-120587159/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888192851/10000000000) := cos_encl2 _ (3407/2048) (isub (-120587159/1250000000) (-888192851/10000000000) (imul_py (-5790303/62500000) (-926441643/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4781099/1250000000) (4781099/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2488339963/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4980275519/5000000000) := sin_encl2 _ (3407/2048) (iadd (2488339963/2500000000) (4980275519/5000000000) (imul_nn (1244614839/1250000000) (4978496089/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-177943/500000000) (177943/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-431425903/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-392248643/10000000000) := imul_px (-431425903/10000000000) (-392248643/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2197828937/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4454495571/10000000000) := imul_nn (2197828937/5000000000) (4454495571/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17924680327/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18100634249/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19085289411/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19304294131/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (486631/262144) := imul_nn (484377/262144) (486631/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3793/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-2816912723/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2734282247/10000000000) := cos_encl2 _ (3793/2048) (isub (-2816912723/10000000000) (-2734282247/10000000000) (imul_py (-2775610311/10000000000) (-2775584659/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-10325603/2500000000) (10325603/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9595058479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9619012871/10000000000) := sin_encl2 _ (3793/2048) (iadd (9595058479/10000000000) (9619012871/10000000000) (imul_nn (9606991283/10000000000) (9607080067/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2983201/2500000000) (2983201/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-575000091/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-110074883/1000000000) := imul_px (-575000091/5000000000) (-110074883/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3862713663/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3926946851/10000000000) := imul_nn (3862713663/10000000000) (3926946851/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3354936029/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16999885419/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11474001537/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11615620491/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2104093/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2113763/1048576) := imul_nn (2104093/1048576) (2113763/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4119/2048) (4835/1048576) (by norm_num) hx7
  have hc7 : (-538128983/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1055391781/2500000000) := cos_encl2 _ (4119/2048) (isub (-538128983/1250000000) (-1055391781/2500000000) (imul_py (-1065830539/2500000000) (-133227401/312500000) pt15.1 hd7.1 (by norm_num)) (imul_px (-10427427/2500000000) (10427427/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (902591219/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532662421/5000000000) := sin_encl2 _ (4119/2048) (iadd (902591219/1000000000) (4532662421/5000000000) (imul_nn (4522785217/5000000000) (4522833299/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4914561/2500000000) (4914561/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-325429943/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-157152827/1000000000) := imul_px (-325429943/2000000000) (-157152827/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3360002519/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1713186011/5000000000) := imul_nn (3360002519/10000000000) (1713186011/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1514753043/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15428357149/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26308005593/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6664403251/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2248591/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2259057/1048576) := imul_nn (2248591/1048576) (2259057/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2201/1024) (5233/1048576) (by norm_num) hx8
  have hc8 : (-1102090819/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2713410913/5000000000) := cos_encl2 _ (2201/1024) (isub (-1102090819/2000000000) (-2713410913/5000000000) (imul_py (-1367168003/2500000000) (-5468603909/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-41782083/10000000000) (41782083/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (521549847/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4199742739/5000000000) := sin_encl2 _ (2201/1024) (iadd (521549847/625000000) (4199742739/5000000000) (imul_nn (1674417877/2000000000) (1674438729/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-27291833/10000000000) (27291833/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1948240517/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1887752129/10000000000) := imul_px (-1948240517/10000000000) (-1887752129/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (725696819/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2969667771/10000000000) := imul_nn (725696819/2500000000) (2969667771/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (13199289913/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (677030251/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29210792869/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1185091231/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (593967/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (596689/262144) := imul_nn (593967/262144) (596689/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4651/2048) (1361/262144) (by norm_num) hx9
  have hc9 : (-810425883/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3201957691/5000000000) := cos_encl2 _ (4651/2048) (isub (-810425883/1250000000) (-3201957691/5000000000) (imul_py (-3221852323/5000000000) (-32218089/50000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-19851209/5000000000) (19851209/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7613577277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (480036827/625000000) := sin_encl2 _ (4651/2048) (iadd (7613577277/10000000000) (480036827/625000000) (imul_nn (3823515861/5000000000) (7647134787/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-6690889/2000000000) (6690889/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2161136719/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-41966149/200000000) := imul_px (-2161136719/10000000000) (-41966149/200000000) hp9 hc9 (by norm_num)
  have hi9 : (311833171/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2500193/9765625) := imul_nn (311833171/1250000000) (2500193/9765625) hp9 hs9 (by norm_num)
  have hS9 : (5519076597/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1144229757/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31705458237/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32187478407/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2489771/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2501205/1048576) := imul_nn (2489771/1048576) (2501205/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2437/1024) (5717/1048576) (by norm_num) hx10
  have hc10 : (-1454839729/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1799708477/2500000000) := cos_encl2 _ (2437/1024) (isub (-1454839729/2000000000) (-1799708477/2500000000) (imul_py (-904571257/1250000000) (-7236462497/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-37628589/10000000000) (37628589/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6862040429/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6941052829/10000000000) := sin_encl2 _ (2437/1024) (iadd (6862040429/10000000000) (6941052829/10000000000) (imul_nn (6901495339/10000000000) (6901597919/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-3945491/1000000000) (3945491/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-143769041/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2235884743/10000000000) := imul_px (-143769041/625000000) (-2235884743/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2131280107/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (43899093/200000000) := imul_nn (2131280107/10000000000) (43899093/200000000) hp10 hs10 (by norm_num)
  have hS10 : (4368924269/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9206412827/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4229592293/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34382433057/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2592949/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2604875/1048576) := imul_nn (2592949/1048576) (2604875/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1269/512) (5963/1048576) (by norm_num) hx11
  have hc11 : (-197900593/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7845887177/10000000000) := cos_encl2 _ (1269/512) (isub (-197900593/250000000) (-7845887177/10000000000) (imul_py (-3940509583/5000000000) (-7880891731/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17502277/5000000000) (17502277/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1222106149/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (775033151/1250000000) := sin_encl2 _ (1269/512) (iadd (1222106149/2000000000) (775033151/1250000000) (imul_nn (615534821/1000000000) (6155447743/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8963493/2000000000) (8963493/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2386771921/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2321718569/10000000000) := imul_px (-2386771921/10000000000) (-2321718569/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1808199937/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (116840691/625000000) := imul_nn (1808199937/10000000000) (116840691/625000000) hp11 hs11 (by norm_num)
  have hS11 : (6351076617/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3442347129/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35644938281/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36251884113/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2686987/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2699253/1048576) := imul_nn (2686987/1048576) (2699253/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1315/512) (6133/1048576) (by norm_num) hx12
  have hc12 : (-527077467/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8369652759/10000000000) := cos_encl2 _ (1315/512) (isub (-527077467/625000000) (-8369652759/10000000000) (imul_py (-8401517969/10000000000) (-4200687131/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-31721503/10000000000) (31721503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4198657/7812500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5472652747/10000000000) := sin_encl2 _ (1315/512) (iadd (4198657/7812500) (5472652747/10000000000) (imul_nn (5423420469/10000000000) (2711756619/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49139509/10000000000) (49139509/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-608617001/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2369656799/10000000000) := imul_px (-608617001/2500000000) (-2369656799/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (760796283/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1579819719/10000000000) := imul_nn (760796283/5000000000) (1579819719/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (3916608613/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4515037459/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (37166530847/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4728962979/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (346637/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (348275/131072) := imul_nn (346637/131072) (348275/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5429/2048) (819/131072) (by norm_num) hx13
  have hc13 : (-442470677/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4395174399/5000000000) := cos_encl2 _ (5429/2048) (isub (-442470677/500000000) (-4395174399/5000000000) (imul_py (-440998363/500000000) (-4409897539/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-736157/250000000) (736157/250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4657351973/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (595958331/1250000000) := sin_encl2 _ (5429/2048) (iadd (4657351973/10000000000) (595958331/1250000000) (imul_nn (4712463311/10000000000) (471255531/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27555669/5000000000) (27555669/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2454387031/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-9558539/40000000) := imul_px (-2454387031/10000000000) (-9558539/40000000) hp13 hc13 (by norm_num)
  have hi13 : (253217941/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (661156761/5000000000) := imul_nn (253217941/2000000000) (661156761/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (731110791/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2125402709/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4804077569/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (19577008677/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-212540271/2000000000) (-44980449/625000000) hM hS13 (by norm_num)
  have e2 := imul_nn (4954204993/1250000000) (40561114853/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-31907031403/10000000000) (-124261007/40000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3331953593/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8776175919/10000000000) := iadd (3331953593/5000000000) (8776175919/10000000000) (iadd (38570938589/10000000000) (39841427669/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (753958003/5000000000) (2201784369/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-19577008677/10000000000) (-18916055427/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (3291833233/2000000000) (8595037893/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3233895647/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5319626881/10000000000) := isub (3233895647/10000000000) (5319626881/10000000000) (isub (20423971433/10000000000) (10889396523/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3331953593/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3233895647/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (65/128) (663/640) (4653165/16777216) (3331953593/5000000000) (3233895647/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (663/640) ≤ t) (h4 : t ≤ (333/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (663/640) ≤ t ∧ t ≤ (333/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (752937/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (756439/1048576) := imul_nn (752937/1048576) (756439/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (737/1024) (1751/1048576) (by norm_num) hx2
  have hc2 : (1501768401/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7530867541/10000000000) := cos_encl2 _ (737/1024) (isub (1501768401/2000000000) (7530867541/10000000000) (imul_nn (751984953/1000000000) (469991251/625000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-440301/400000000) (440301/400000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6579224271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6604348047/10000000000) := sin_encl2 _ (737/1024) (iadd (6579224271/10000000000) (6604348047/10000000000) (imul_nn (6591781563/10000000000) (1318358151/2000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-3139323/2500000000) (3139323/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5280877273/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2662564381/5000000000) := imul_nn (5280877273/10000000000) (2662564381/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (185083537/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4669980391/10000000000) := imul_nn (185083537/400000000) (4669980391/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15280877273/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7662564381/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (185083537/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4669980391/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (596643/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (599389/524288) := imul_nn (596643/524288) (599389/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (73/64) (1373/524288) (by norm_num) hx3
  have hc3 : (4146448933/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (131064603/312500000) := cos_encl2 _ (73/64) (isub (4146448933/10000000000) (131064603/312500000) (imul_nn (1042562741/2500000000) (834053053/2000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-23802031/10000000000) (23802031/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1134748867/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (45499321/50000000) := sin_encl2 _ (73/64) (iadd (1134748867/1250000000) (45499321/50000000) (imul_nn (568056999/625000000) (568058947/625000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-1365131/1250000000) (1365131/1250000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2373493743/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2421446589/10000000000) := imul_nn (2373493743/10000000000) (2421446589/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5196387327/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5253810579/10000000000) := imul_nn (5196387327/10000000000) (5253810579/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2206796377/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17746575351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1227934469/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (992379097/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1505875/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1512877/1048576) := imul_nn (1505875/1048576) (1512877/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (737/512) (3501/1048576) (by norm_num) hx4
  have hc4 : (1276551067/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (335689873/2500000000) := cos_encl2 _ (737/512) (isub (1276551067/10000000000) (335689873/2500000000) (imul_nn (1309651629/10000000000) (130965893/1000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-16550281/5000000000) (16550281/5000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9909440777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9918241453/10000000000) := sin_encl2 _ (737/512) (iadd (9909440777/10000000000) (9918241453/10000000000) (imul_nn (1982762697/2000000000) (1982773749/2000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-1093177/2500000000) (1093177/2500000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (631399883/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (671379907/10000000000) := imul_nn (631399883/10000000000) (671379907/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4901347009/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4959121909/10000000000) := imul_nn (4901347009/10000000000) (4959121909/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18285770899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9208977629/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14724822761/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14882912879/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (873975/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (878089/524288) := imul_nn (873975/524288) (878089/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1711/1024) (2057/524288) (by norm_num) hx5
  have hc5 : (-519193961/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-960304721/10000000000) := cos_encl2 _ (1711/1024) (isub (-519193961/5000000000) (-960304721/10000000000) (imul_py (-124918771/1250000000) (-39973699/400000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-19518877/5000000000) (19518877/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2486485553/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (622116283/625000000) := sin_encl2 _ (1711/1024) (iadd (2486485553/2500000000) (622116283/625000000) (imul_nn (9949863079/10000000000) (9949939661/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-3920867/10000000000) (3920867/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-464381377/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-212047543/5000000000) := imul_px (-464381377/10000000000) (-212047543/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (878476411/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4451503483/10000000000) := imul_nn (878476411/2000000000) (4451503483/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8910694761/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4498465043/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1194825301/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9667208181/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1946315/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1955125/1048576) := imul_nn (1946315/1048576) (1955125/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1905/1024) (4405/1048576) (by norm_num) hx6
  have hc6 : (-2895520587/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2814974301/10000000000) := cos_encl2 _ (1905/1024) (isub (-2895520587/10000000000) (-2814974301/10000000000) (imul_py (-1427630021/5000000000) (-1427617423/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-8052109/2000000000) (8052109/2000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9571630291/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (149932881/156250000) := sin_encl2 _ (1905/1024) (iadd (9571630291/10000000000) (149932881/156250000) (imul_nn (4791812527/5000000000) (9583709621/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-11994763/10000000000) (11994763/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-591045859/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-113323329/1000000000) := imul_px (-591045859/5000000000) (-113323329/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1926641051/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1958715599/5000000000) := imul_nn (1926641051/5000000000) (1958715599/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4159824451/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8430313441/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11485243459/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (581296189/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1056881/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1061775/524288) := imul_nn (1056881/524288) (1061775/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2069/1024) (2447/524288) (by norm_num) hx7
  have hc7 : (-137159047/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4304977631/10000000000) := cos_encl2 _ (2069/1024) (isub (-137159047/312500000) (-4304977631/10000000000) (imul_py (-2173528621/5000000000) (-4347009893/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-21016131/5000000000) (21016131/5000000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4492669277/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (902601453/1000000000) := sin_encl2 _ (2069/1024) (iadd (4492669277/5000000000) (902601453/1000000000) (imul_nn (9005627497/10000000000) (9005725587/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-20288943/10000000000) (20288943/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1658920529/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1602578817/10000000000) := imul_px (-1658920529/10000000000) (-1602578817/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3344898503/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (682302823/2000000000) := imul_nn (3344898503/10000000000) (682302823/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (599215091/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3051609613/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26315385421/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1066534467/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (564703/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (567329/262144) := imul_nn (564703/262144) (567329/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2211/1024) (1313/262144) (by norm_num) hx8
  have hc8 : (-5591833953/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5508435731/10000000000) := cos_encl2 _ (2211/1024) (isub (-5591833953/10000000000) (-5508435731/10000000000) (imul_py (-1387542413/2500000000) (-86720313/156250000) pt42.1 hd8.1 (by norm_num)) (imul_px (-41664301/10000000000) (41664301/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (259077713/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8346189401/10000000000) := sin_encl2 _ (2211/1024) (iadd (259077713/312500000) (8346189401/10000000000) (imul_nn (8318285937/10000000000) (207959757/250000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-27799121/10000000000) (27799121/10000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-988506327/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1916142009/10000000000) := imul_px (-988506327/5000000000) (-1916142009/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (720973741/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (590164951/2000000000) := imul_nn (720973741/2500000000) (590164951/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (13003364621/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1667738257/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5839856077/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2961418643/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (596643/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (599389/262144) := imul_nn (596643/262144) (599389/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (73/32) (1373/262144) (by norm_num) hx9
  have hc9 : (-6561481837/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1620495939/2500000000) := cos_encl2 _ (73/32) (isub (-6561481837/10000000000) (-1620495939/2500000000) (imul_py (-1630444381/2500000000) (-6521688069/10000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-39704313/10000000000) (39704313/10000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3773199239/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7614819113/10000000000) := sin_encl2 _ (73/32) (iadd (3773199239/5000000000) (7614819113/10000000000) (imul_nn (3790278403/5000000000) (1516132157/2000000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-4269791/1250000000) (4269791/1250000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-273395207/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-106194367/500000000) := imul_px (-273395207/1250000000) (-106194367/500000000) hp9 hc9 (by norm_num)
  have hi9 : (2472653557/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2538274249/10000000000) := imul_nn (2472653557/10000000000) (2538274249/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2163240593/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2804504679/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15835966971/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32152460679/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1250491/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1256261/524288) := imul_nn (1250491/524288) (1256261/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (153/64) (2885/524288) (by norm_num) hx10
  have hc10 : (-459239803/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9090789/12500000) := cos_encl2 _ (153/64) (isub (-459239803/625000000) (-9090789/12500000) (imul_py (-7310289363/10000000000) (-1462035737/2000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-7509497/2000000000) (7509497/2000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3391567489/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3431845479/5000000000) := sin_encl2 _ (153/64) (iadd (3391567489/5000000000) (3431845479/5000000000) (imul_nn (3411680657/5000000000) (3411732311/5000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-1257073/312500000) (1257073/312500000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2323591111/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2258805433/10000000000) := imul_px (-2323591111/10000000000) (-2258805433/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (16854183/80000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2170490667/10000000000) := imul_nn (16854183/80000000) (2170490667/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4246305927/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8959213283/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33778706817/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (17161475673/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2604735/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2616641/1048576) := imul_nn (2604735/1048576) (2616641/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5099/2048) (5953/1048576) (by norm_num) hx11
  have hc11 : (-998011309/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1978769999/2500000000) := cos_encl2 _ (5099/2048) (isub (-998011309/1250000000) (-1978769999/2500000000) (imul_py (-7949649291/10000000000) (-7949521177/10000000000) pt45.1 hd11.1 (by norm_num)) (imul_px (-34441181/10000000000) (34441181/10000000000) pt45.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3010662097/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6111685829/10000000000) := sin_encl2 _ (5099/2048) (iadd (3010662097/5000000000) (6111685829/10000000000) (imul_nn (94788377/156250000) (1213310779/2000000000) pt45.2 hd11.1 (by norm_num)) (imul_nx (-22565967/5000000000) (22565967/5000000000) pt45.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2407294827/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2342193787/10000000000) := imul_px (-2407294827/10000000000) (-2342193787/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1781802347/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (921371679/5000000000) := imul_nn (1781802347/10000000000) (921371679/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (6085317027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (827127437/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8890127291/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2260355919/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (674813/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (677891/262144) := imul_nn (674813/262144) (677891/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1321/512) (1539/262144) (by norm_num) hx12
  have hc12 : (-8495756709/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8433090279/10000000000) := cos_encl2 _ (1321/512) (isub (-8495756709/10000000000) (-8433090279/10000000000) (imul_py (-846449643/1000000000) (-4232175279/5000000000) pt46.1 hd12.1 (by norm_num)) (imul_px (-31260279/10000000000) (31260279/10000000000) pt46.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5274902513/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1343595333/2500000000) := sin_encl2 _ (1321/512) (iadd (5274902513/10000000000) (1343595333/2500000000) (imul_nn (5324596041/10000000000) (1331171951/2500000000) pt46.2 hd12.1 (by norm_num)) (imul_nx (-6211691/1250000000) (6211691/1250000000) pt46.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2452515187/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2387617539/10000000000) := imul_px (-2452515187/10000000000) (-2387617539/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1493456057/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (387862797/2500000000) := imul_nn (1493456057/10000000000) (387862797/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (45410023/125000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4229401957/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (37053965221/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9429286473/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (348261/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (349851/131072) := imul_nn (348261/131072) (349851/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2727/1024) (795/131072) (by norm_num) hx13
  have hc13 : (-8904763251/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2212185871/2500000000) := cos_encl2 _ (2727/1024) (isub (-8904763251/10000000000) (-2212185871/2500000000) (imul_py (-887683501/1000000000) (-355066869/400000000) pt47.1 hd13.1 (by norm_num)) (imul_px (-27928241/10000000000) (27928241/10000000000) pt47.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1137653821/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4658382537/10000000000) := sin_encl2 _ (2727/1024) (iadd (1137653821/2500000000) (4658382537/10000000000) (imul_nn (4604456561/10000000000) (230227063/500000000) pt47.2 hd13.1 (by norm_num)) (imul_nx (-53841277/10000000000) (53841277/10000000000) pt47.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2469738287/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1202754601/5000000000) := imul_px (-2469738287/10000000000) (-1202754601/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (618536799/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1292003547/10000000000) := imul_nn (618536799/5000000000) (1292003547/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1163063553/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (364778551/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (38291038819/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (39009149439/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14 : (716675/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (719997/262144) := imul_nn (716675/262144) (719997/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1403/512) (1661/262144) (by norm_num) hx14
  have hc14 : (-115375821/125000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9180373653/10000000000) := cos_encl2 _ (1403/512) (isub (-115375821/125000000) (-9180373653/10000000000) (imul_py (-460265603/500000000) (-9205127273/10000000000) pt48.1 hd14.1 (by norm_num)) (imul_px (-1237681/500000000) (1237681/500000000) pt48.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (3848285167/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3965017213/10000000000) := sin_encl2 _ (1403/512) (iadd (3848285167/10000000000) (3965017213/10000000000) (imul_nn (1953305989/5000000000) (1953345201/5000000000) pt48.2 hd14.1 (by norm_num)) (imul_nx (-58326811/10000000000) (58326811/10000000000) pt48.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1233420073/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2403487951/10000000000) := imul_px (-1233420073/5000000000) (-2403487951/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1007508777/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (264923999/2500000000) := imul_nn (1007508777/10000000000) (264923999/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1303776593/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-144898799/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9824636899/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8013769087/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (28526951/1000000000) (651888297/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (814216783/200000000) (41696642281/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8633940511/2500000000) (-16824415657/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (807543327/1250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (135932801/156250000) := iadd (807543327/1250000000) (135932801/156250000) (iadd (2049805433/500000000) (21174265289/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-678371259/5000000000) (-300212199/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-10017211359/5000000000) (-9671126947/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (7052561439/5000000000) (1854467993/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (393720929/1250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2664437721/5000000000) := isub (393720929/1250000000) (2664437721/5000000000) (isub (1124094461/625000000) (242924979/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (807543327/1250000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (393720929/1250000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (65/128) (333/320) (2241951/8388608) (807543327/1250000000) (393720929/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (663/640)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (663/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (374635/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (376469/524288) := imul_nn (374635/524288) (376469/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1467/2048) (917/524288) (by norm_num) hx2
  have hc2 : (470678173/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (944228857/1250000000) := cos_encl2 _ (1467/2048) (isub (470678173/625000000) (944228857/1250000000) (imul_nn (7542335043/10000000000) (7542346581/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-459371/400000000) (459371/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (819105969/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6579241511/10000000000) := sin_encl2 _ (1467/2048) (iadd (819105969/1250000000) (6579241511/10000000000) (imul_nn (6566039609/10000000000) (3283024827/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13191857/10000000000) (13191857/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (16461727/31250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5312519637/10000000000) := imul_nn (16461727/31250000) (5312519637/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4583649591/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (289193907/625000000) := imul_nn (4583649591/10000000000) (289193907/625000000) hp2 hs2 (by norm_num)
  have hS2 : (47711727/31250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15312519637/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4583649591/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (289193907/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1193847/1048576) := imul_nn (1187977/1048576) (1193847/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1163/1024) (2935/1048576) (by norm_num) hx3
  have hc3 : (2094597753/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (847995589/2000000000) := cos_encl2 _ (1163/1024) (isub (2094597753/5000000000) (847995589/2000000000) (imul_nn (421457847/1000000000) (4214594981/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6345741/2500000000) (6345741/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9056639941/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4540134529/5000000000) := sin_encl2 _ (1163/1024) (iadd (9056639941/10000000000) (4540134529/5000000000) (imul_nn (9068436737/10000000000) (4534236131/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2949199/2500000000) (2949199/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (18573977/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2427032511/10000000000) := imul_nn (18573977/78125000) (2427032511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5139860669/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1299423517/2500000000) := imul_nn (5139860669/10000000000) (1299423517/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (275706589/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4434888037/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (486175513/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (491239829/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1499061/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1506379/1048576) := imul_nn (1499061/1048576) (1506379/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2935/2048) (3659/1048576) (by norm_num) hx4
  have hc4 : (1337988913/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407126637/10000000000) := cos_encl2 _ (2935/2048) (isub (1337988913/10000000000) (1407126637/10000000000) (imul_nn (343138399/2500000000) (686280977/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34564683/10000000000) (34564683/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9900505953/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9910145357/10000000000) := sin_encl2 _ (2935/2048) (iadd (9900505953/10000000000) (9910145357/10000000000) (imul_nn (9905295501/10000000000) (9905355809/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1197387/2500000000) (1197387/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (654659091/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (347992397/5000000000) := imul_nn (654659091/10000000000) (347992397/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4844177829/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4901698459/10000000000) := imul_nn (4844177829/10000000000) (4901698459/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18299880787/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9217768471/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14567688089/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14726495039/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (435089/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (437103/262144) := imul_nn (435089/262144) (437103/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3407/2048) (1007/262144) (by norm_num) hx5
  have hc5 : (-120587159/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888192851/10000000000) := cos_encl2 _ (3407/2048) (isub (-120587159/1250000000) (-888192851/10000000000) (imul_py (-5790303/62500000) (-926441643/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4781099/1250000000) (4781099/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2488339963/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4980275519/5000000000) := sin_encl2 _ (3407/2048) (iadd (2488339963/2500000000) (4980275519/5000000000) (imul_nn (1244614839/1250000000) (4978496089/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-177943/500000000) (177943/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-426035237/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-24209217/625000000) := imul_px (-426035237/10000000000) (-24209217/625000000) hp5 hc5 (by norm_num)
  have hi5 : (4340733857/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (879767331/2000000000) := imul_nn (4340733857/10000000000) (879767331/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (357476911/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1804818947/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9454210973/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9562665847/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (486631/262144) := imul_nn (484377/262144) (486631/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3793/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-2816912723/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2734282247/10000000000) := cos_encl2 _ (3793/2048) (isub (-2816912723/10000000000) (-2734282247/10000000000) (imul_py (-2775610311/10000000000) (-2775584659/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-10325603/2500000000) (10325603/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9595058479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9619012871/10000000000) := sin_encl2 _ (3793/2048) (iadd (9595058479/10000000000) (9619012871/10000000000) (imul_nn (9606991283/10000000000) (9607080067/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2983201/2500000000) (2983201/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-141751811/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-217089567/2000000000) := imul_px (-141751811/1250000000) (-217089567/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (238063743/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (484044991/1250000000) := imul_nn (238063743/625000000) (484044991/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (8369915531/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3392548327/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11358720917/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11498845811/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (2104093/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2113763/1048576) := imul_nn (2104093/1048576) (2113763/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4119/2048) (4835/1048576) (by norm_num) hx7
  have hc7 : (-538128983/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1055391781/2500000000) := cos_encl2 _ (4119/2048) (isub (-538128983/1250000000) (-1055391781/2500000000) (imul_py (-1065830539/2500000000) (-133227401/312500000) pt15.1 hd7.1 (by norm_num)) (imul_px (-10427427/2500000000) (10427427/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (902591219/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4532662421/5000000000) := sin_encl2 _ (4119/2048) (iadd (902591219/1000000000) (4532662421/5000000000) (imul_nn (4522785217/5000000000) (4522833299/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4914561/2500000000) (4914561/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-160260029/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1547817897/10000000000) := imul_px (-160260029/1000000000) (-1547817897/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (51707947/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3374677047/10000000000) := imul_nn (51707947/156250000) (3374677047/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3784307693/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7707461869/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13013375221/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26372368669/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (2248591/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2259057/1048576) := imul_nn (2248591/1048576) (2259057/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2201/1024) (5233/1048576) (by norm_num) hx8
  have hc8 : (-1102090819/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2713410913/5000000000) := cos_encl2 _ (2201/1024) (isub (-1102090819/2000000000) (-2713410913/5000000000) (imul_py (-1367168003/2500000000) (-5468603909/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-41782083/10000000000) (41782083/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (521549847/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4199742739/5000000000) := sin_encl2 _ (2201/1024) (iadd (521549847/625000000) (4199742739/5000000000) (imul_nn (1674417877/2000000000) (1674438729/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-27291833/10000000000) (27291833/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-239605719/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-18573323/100000000) := imul_px (-239605719/1250000000) (-18573323/100000000) hp8 hc8 (by norm_num)
  have hi8 : (2856010853/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2921813299/10000000000) := imul_nn (2856010853/10000000000) (2921813299/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (661019251/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6778795719/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5776552259/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1830886373/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (593967/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (596689/262144) := imul_nn (593967/262144) (596689/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4651/2048) (1361/262144) (by norm_num) hx9
  have hc9 : (-810425883/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3201957691/5000000000) := cos_encl2 _ (4651/2048) (isub (-810425883/1250000000) (-3201957691/5000000000) (imul_py (-3221852323/5000000000) (-32218089/50000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-19851209/5000000000) (19851209/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7613577277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (480036827/625000000) := sin_encl2 _ (4651/2048) (iadd (7613577277/10000000000) (480036827/625000000) (imul_nn (3823515861/5000000000) (7647134787/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-6690889/2000000000) (6690889/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1062177817/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-206259569/1000000000) := imul_px (-1062177817/5000000000) (-206259569/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1226103933/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2516624801/10000000000) := imul_nn (1226103933/5000000000) (2516624801/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5548014693/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2873748937/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31334969161/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31810806769/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (2489771/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2501205/1048576) := imul_nn (2489771/1048576) (2501205/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2437/1024) (5717/1048576) (by norm_num) hx10
  have hc10 : (-1454839729/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1799708477/2500000000) := cos_encl2 _ (2437/1024) (isub (-1454839729/2000000000) (-1799708477/2500000000) (imul_py (-904571257/1250000000) (-7236462497/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-37628589/10000000000) (37628589/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6862040429/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6941052829/10000000000) := sin_encl2 _ (2437/1024) (iadd (6862040429/10000000000) (6941052829/10000000000) (imul_nn (6901495339/10000000000) (6901597919/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-3945491/1000000000) (3945491/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1129647217/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1098011637/5000000000) := imul_px (-1129647217/5000000000) (-1098011637/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (418656707/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1077911313/5000000000) := imul_nn (418656707/2000000000) (1077911313/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1104591869/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4649486237/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4178531587/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6793325879/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-915367603/2000000000) (-1070073373/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (4309110699/1250000000) (35187305139/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-1129647217/500000000) (-1098011637/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7303103237/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8946778907/10000000000) := iadd (7303103237/10000000000) (8946778907/10000000000) (iadd (29896047577/10000000000) (30907011647/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9112882919/10000000000) (4816577149/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-8358975203/5000000000) (-16191809899/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (418656707/200000000) (1077911313/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1873233279/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2709134677/5000000000) := isub (1873233279/5000000000) (2709134677/5000000000) (isub (12652346409/5000000000) (411736011/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7303103237/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1873233279/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (65/128) (33/64) (663/640) (2605419/8388608) (7303103237/10000000000) (1873233279/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (663/640) ≤ t) (h4 : t ≤ (333/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (663/640) ≤ t ∧ t ≤ (333/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (752937/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (756439/1048576) := imul_nn (752937/1048576) (756439/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (737/1024) (1751/1048576) (by norm_num) hx2
  have hc2 : (1501768401/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7530867541/10000000000) := cos_encl2 _ (737/1024) (isub (1501768401/2000000000) (7530867541/10000000000) (imul_nn (751984953/1000000000) (469991251/625000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-440301/400000000) (440301/400000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6579224271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6604348047/10000000000) := sin_encl2 _ (737/1024) (iadd (6579224271/10000000000) (6604348047/10000000000) (imul_nn (6591781563/10000000000) (1318358151/2000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-3139323/2500000000) (3139323/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (656544717/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (529636981/1000000000) := imul_nn (656544717/1250000000) (529636981/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (920419939/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4644759641/10000000000) := imul_nn (920419939/2000000000) (4644759641/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1906544717/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1529636981/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (920419939/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4644759641/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (596643/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (599389/524288) := imul_nn (596643/524288) (599389/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (73/64) (1373/524288) (by norm_num) hx3
  have hc3 : (4146448933/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (131064603/312500000) := cos_encl2 _ (73/64) (isub (4146448933/10000000000) (131064603/312500000) (imul_nn (1042562741/2500000000) (834053053/2000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-23802031/10000000000) (23802031/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1134748867/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (45499321/50000000) := sin_encl2 _ (73/64) (iadd (1134748867/1250000000) (45499321/50000000) (imul_nn (568056999/625000000) (568058947/625000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-1365131/1250000000) (1365131/1250000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (47064187/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2400752507/10000000000) := imul_nn (47064187/200000000) (2400752507/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (321998617/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5208910647/10000000000) := imul_nn (321998617/625000000) (5208910647/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8802783543/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17697122317/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9754077567/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (615854393/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1505875/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1512877/1048576) := imul_nn (1505875/1048576) (1512877/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (737/512) (3501/1048576) (by norm_num) hx4
  have hc4 : (1276551067/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (335689873/2500000000) := cos_encl2 _ (737/512) (isub (1276551067/10000000000) (335689873/2500000000) (imul_nn (1309651629/10000000000) (130965893/1000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-16550281/5000000000) (16550281/5000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9909440777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9918241453/10000000000) := sin_encl2 _ (737/512) (iadd (9909440777/10000000000) (9918241453/10000000000) (imul_nn (1982762697/2000000000) (1982773749/2000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-1093177/2500000000) (1093177/2500000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (31229921/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (664147891/10000000000) := imul_nn (31229921/500000000) (664147891/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4848549513/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4905702903/10000000000) := imul_nn (4848549513/10000000000) (4905702903/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9115082753/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (286894847/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (365065677/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14759373191/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (873975/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (878089/524288) := imul_nn (873975/524288) (878089/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1711/1024) (2057/524288) (by norm_num) hx5
  have hc5 : (-519193961/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-960304721/10000000000) := cos_encl2 _ (1711/1024) (isub (-519193961/5000000000) (-960304721/10000000000) (imul_py (-124918771/1250000000) (-39973699/400000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-19518877/5000000000) (19518877/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2486485553/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (622116283/625000000) := sin_encl2 _ (1711/1024) (iadd (2486485553/2500000000) (622116283/625000000) (imul_nn (9949863079/10000000000) (9949939661/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-3920867/10000000000) (3920867/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-114644733/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-52349499/1250000000) := imul_px (-114644733/2500000000) (-52349499/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4337498969/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4395881953/10000000000) := imul_nn (4337498969/10000000000) (4395881953/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8885793287/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2242809277/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18940126049/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2394406893/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (1946315/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1955125/1048576) := imul_nn (1946315/1048576) (1955125/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1905/1024) (4405/1048576) (by norm_num) hx6
  have hc6 : (-2895520587/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2814974301/10000000000) := cos_encl2 _ (1905/1024) (isub (-2895520587/10000000000) (-2814974301/10000000000) (imul_py (-1427630021/5000000000) (-1427617423/5000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-8052109/2000000000) (8052109/2000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9571630291/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (149932881/156250000) := sin_encl2 _ (1905/1024) (iadd (9571630291/10000000000) (149932881/156250000) (imul_nn (4791812527/5000000000) (9583709621/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-11994763/10000000000) (11994763/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1165659933/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-223496149/2000000000) := imul_px (-1165659933/10000000000) (-223496149/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (379971943/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (965744137/2500000000) := imul_nn (379971943/1000000000) (965744137/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (16605926641/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16824993471/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22739845479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5754557923/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (1056881/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1061775/524288) := imul_nn (1056881/524288) (1061775/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2069/1024) (2447/524288) (by norm_num) hx7
  have hc7 : (-137159047/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4304977631/10000000000) := cos_encl2 _ (2069/1024) (isub (-137159047/312500000) (-4304977631/10000000000) (imul_py (-2173528621/5000000000) (-4347009893/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-21016131/5000000000) (21016131/5000000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4492669277/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (902601453/1000000000) := sin_encl2 _ (2069/1024) (iadd (4492669277/5000000000) (902601453/1000000000) (imul_nn (9005627497/10000000000) (9005725587/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-20288943/10000000000) (20288943/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-326778353/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-157839997/1000000000) := imul_px (-326778353/2000000000) (-157839997/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1647216237/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3360043307/10000000000) := imul_nn (1647216237/5000000000) (3360043307/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3743008719/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15246593501/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26034277953/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26378274999/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (564703/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (567329/262144) := imul_nn (564703/262144) (567329/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2211/1024) (1313/262144) (by norm_num) hx8
  have hc8 : (-5591833953/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5508435731/10000000000) := cos_encl2 _ (2211/1024) (isub (-5591833953/10000000000) (-5508435731/10000000000) (imul_py (-1387542413/2500000000) (-86720313/156250000) pt42.1 hd8.1 (by norm_num)) (imul_px (-41664301/10000000000) (41664301/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (259077713/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8346189401/10000000000) := sin_encl2 _ (2211/1024) (iadd (259077713/312500000) (8346189401/10000000000) (imul_nn (8318285937/10000000000) (207959757/250000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-27799121/10000000000) (27799121/10000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-972577121/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1885264697/10000000000) := imul_px (-972577121/5000000000) (-1885264697/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2837422979/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2903273927/10000000000) := imul_nn (2837422979/10000000000) (2903273927/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6513440317/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3340332201/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7217925233/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14640774463/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (596643/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (599389/262144) := imul_nn (596643/262144) (599389/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (73/32) (1373/262144) (by norm_num) hx9
  have hc9 : (-6561481837/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1620495939/2500000000) := cos_encl2 _ (73/32) (isub (-6561481837/10000000000) (-1620495939/2500000000) (imul_py (-1630444381/2500000000) (-6521688069/10000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-39704313/10000000000) (39704313/10000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3773199239/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7614819113/10000000000) := sin_encl2 _ (73/32) (iadd (3773199239/5000000000) (7614819113/10000000000) (imul_nn (3790278403/5000000000) (1516132157/2000000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-4269791/1250000000) (4269791/1250000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-537484411/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2087740227/10000000000) := imul_px (-537484411/2500000000) (-2087740227/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2430570681/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1247537269/5000000000) := imul_nn (2430570681/10000000000) (1247537269/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1087694299/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11273588577/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31302271613/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3972077933/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (1250491/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1256261/524288) := imul_nn (1250491/524288) (1256261/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (153/64) (2885/524288) (by norm_num) hx10
  have hc10 : (-459239803/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9090789/12500000) := cos_encl2 _ (153/64) (isub (-459239803/625000000) (-9090789/12500000) (imul_py (-7310289363/10000000000) (-1462035737/2000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-7509497/2000000000) (7509497/2000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3391567489/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3431845479/5000000000) := sin_encl2 _ (153/64) (iadd (3391567489/5000000000) (3431845479/5000000000) (imul_nn (3411680657/5000000000) (3411732311/5000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-1257073/312500000) (1257073/312500000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1141082867/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2218535333/10000000000) := imul_px (-1141082867/5000000000) (-2218535333/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2069213219/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2131794791/10000000000) := imul_nn (2069213219/10000000000) (2131794791/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1074347157/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2263763311/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1042858901/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6781683651/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-4456784019/10000000000) (-4163095233/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (4321346571/1250000000) (35285947747/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-1141082867/500000000) (-2218535333/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7292331209/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (558593699/625000000) := iadd (7292331209/10000000000) (558593699/625000000) (iadd (30113988549/10000000000) (15561426257/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8903652063/10000000000) (9422914783/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1668929961/1000000000) (-3232862593/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (2069213219/1000000000) (2131794791/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1875008559/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (5420082203/10000000000) := isub (1875008559/5000000000) (5420082203/10000000000) (isub (6266991257/2500000000) (26112214393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7292331209/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1875008559/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (65/128) (33/64) (333/320) (2605419/8388608) (7292331209/10000000000) (1875008559/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (333/320) ≤ t) (h4 : t ≤ (669/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (333/320) ≤ t ∧ t ≤ (669/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (94543/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95025/131072) := imul_nn (94543/131072) (95025/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1481/2048) (241/131072) (by norm_num) hx2
  have hc2 : (1497021103/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (469340813/625000000) := cos_encl2 _ (1481/2048) (isub (1497021103/2000000000) (469340813/625000000) (imul_nn (1874318231/2500000000) (7497285599/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-12167409/10000000000) (12167409/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6603658519/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6631239987/10000000000) := sin_encl2 _ (1481/2048) (iadd (6603658519/10000000000) (6631239987/10000000000) (imul_nn (6617443659/10000000000) (6617454847/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-689257/500000000) (689257/500000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (658022961/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5309986397/10000000000) := imul_nn (658022961/1250000000) (5309986397/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (928854547/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1172248967/2500000000) := imul_nn (928854547/2000000000) (1172248967/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1908022961/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15309986397/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (928854547/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1172248967/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1198777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1204551/1048576) := imul_nn (1198777/1048576) (1204551/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2347/2048) (2887/1048576) (by norm_num) hx3
  have hc3 : (4096286647/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4146473293/10000000000) := cos_encl2 _ (2347/2048) (isub (4096286647/10000000000) (4146473293/10000000000) (imul_nn (4121372159/10000000000) (4121387781/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-3135689/1250000000) (3135689/1250000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9099829051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1140319759/1250000000) := sin_encl2 _ (2347/2048) (iadd (9099829051/10000000000) (1140319759/1250000000) (imul_nn (4555588147/5000000000) (9111210829/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-11347243/10000000000) (11347243/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (146548753/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2393968171/10000000000) := imul_nn (146548753/625000000) (2393968171/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2604443907/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (41147757/78125000) := imul_nn (2604443907/5000000000) (41147757/78125000) hp3 hs3 (by norm_num)
  have hS3 : (2201120467/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2212994321/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9853160549/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2488977191/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1512561/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1519503/1048576) := imul_nn (1512561/1048576) (1519503/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2961/2048) (3471/1048576) (by norm_num) hx4
  have hc4 : (303463131/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (639773459/5000000000) := cos_encl2 _ (2961/2048) (isub (303463131/2500000000) (639773459/5000000000) (imul_nn (249339261/2000000000) (1246703137/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-32843781/10000000000) (32843781/10000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9917801023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2481527267/2500000000) := sin_encl2 _ (2961/2048) (iadd (9917801023/10000000000) (2481527267/2500000000) (imul_nn (1984385573/2000000000) (4960991113/5000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-2063421/5000000000) (2063421/5000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (600388313/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (159943403/2500000000) := imul_nn (600388313/10000000000) (159943403/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4905482103/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2481527859/5000000000) := imul_nn (4905482103/10000000000) (2481527859/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18209352049/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (917186409/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3689660663/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7459482241/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1756177/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1764335/1048576) := imul_nn (1756177/1048576) (1764335/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1719/1024) (4079/1048576) (by norm_num) hx5
  have hc5 : (-111572687/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-207674109/2000000000) := cos_encl2 _ (1719/1024) (isub (-111572687/1000000000) (-207674109/2000000000) (imul_py (-1077052783/10000000000) (-134630579/1250000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-38674087/10000000000) (38674087/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1242195459/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9946018447/10000000000) := sin_encl2 _ (1719/1024) (iadd (1242195459/1250000000) (9946018447/10000000000) (imul_nn (1242719181/1250000000) (9941828671/10000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-261861/625000000) (261861/625000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-498968419/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-458570947/10000000000) := imul_px (-498968419/10000000000) (-458570947/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2194340939/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1111999099/2500000000) := imul_nn (2194340939/5000000000) (1111999099/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1771038363/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17885157233/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1914732453/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9683480439/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1954919/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1963929/1048576) := imul_nn (1954919/1048576) (1963929/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3827/2048) (4505/1048576) (by norm_num) hx6
  have hc6 : (-2975784313/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2893614677/10000000000) := cos_encl2 _ (3827/2048) (isub (-2975784313/10000000000) (-2893614677/10000000000) (imul_py (-1467356519/5000000000) (-11463617/39062500) pt73.1 hd6.1 (by norm_num)) (imul_px (-1642851/400000000) (1642851/400000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2386745547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9572287249/10000000000) := sin_encl2 _ (3827/2048) (iadd (2386745547/2500000000) (9572287249/10000000000) (imul_nn (2389897651/2500000000) (9559678833/10000000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-394013/312500000) (394013/312500000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-607429629/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-5824459/50000000) := imul_px (-607429629/5000000000) (-5824459/50000000) hp6 hc6 (by norm_num)
  have hi6 : (768671887/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3907871189/10000000000) := imul_nn (768671887/2000000000) (3907871189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4123881093/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16720265433/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4598136793/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23274832067/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (530713/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (533223/262144) := imul_nn (530713/262144) (533223/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1039/512) (1255/262144) (by norm_num) hx7
  have hc7 : (-4468970051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1095764911/2500000000) := cos_encl2 _ (1039/512) (isub (-4468970051/10000000000) (-1095764911/2500000000) (imul_py (-4426040209/10000000000) (-2212994743/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-21464921/5000000000) (21464921/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8945879499/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8988361113/10000000000) := sin_encl2 _ (1039/512) (iadd (8945879499/10000000000) (8988361113/10000000000) (imul_nn (2241767231/2500000000) (1120896461/1250000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-847577/400000000) (847577/400000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1689112549/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1631645769/10000000000) := imul_px (-1689112549/10000000000) (-1631645769/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3330209403/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (679456491/2000000000) := imul_nn (3330209403/10000000000) (679456491/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (14806411823/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (943038729/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3290111671/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13336057261/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2269033/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2279575/1048576) := imul_nn (2269033/1048576) (2279575/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2221/1024) (5271/1048576) (by norm_num) hx8
  have hc8 : (-5672678571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5589526261/10000000000) := cos_encl2 _ (2221/1024) (isub (-5672678571/10000000000) (-5589526261/10000000000) (imul_py (-563113799/1000000000) (-2815533421/5000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-41540581/10000000000) (41540581/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1647076501/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8292100319/10000000000) := sin_encl2 _ (2221/1024) (iadd (1647076501/2000000000) (8292100319/10000000000) (imul_nn (8263689207/10000000000) (8263793617/10000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-14153351/5000000000) (14153351/5000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1002797777/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-194434983/1000000000) := imul_px (-1002797777/5000000000) (-194434983/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2864726603/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2931701369/10000000000) := imul_nn (2864726603/10000000000) (2931701369/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12800816269/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6572134917/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29185619971/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29603815891/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (599319/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (602089/262144) := imul_nn (599319/262144) (602089/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4693/2048) (1385/262144) (by norm_num) hx9
  have hc9 : (-6638860603/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-262375067/400000000) := cos_encl2 _ (4693/2048) (isub (-6638860603/10000000000) (-262375067/400000000) (imul_py (-1649791173/2500000000) (-3299536293/5000000000) pt76.1 hd9.1 (by norm_num)) (imul_px (-39695911/10000000000) (39695911/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (373920957/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (301930219/400000000) := sin_encl2 _ (4693/2048) (iadd (373920957/500000000) (301930219/400000000) (imul_nn (60106279/80000000) (375669487/500000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-6973147/2000000000) (6973147/2000000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-221295459/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-214924591/1000000000) := imul_px (-221295459/1000000000) (-214924591/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (2450379441/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2516086359/10000000000) := imul_nn (2450379441/10000000000) (2516086359/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10587861679/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2748755981/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7908999853/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (128479609/40000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (39253/16384) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (39435/16384) := imul_nn (39253/16384) (39435/16384) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2459/1024) (91/16384) (by norm_num) hx10
  have hc10 : (-7420625651/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1469118137/2000000000) := cos_encl2 _ (2459/1024) (isub (-7420625651/10000000000) (-1469118137/2000000000) (imul_py (-738316511/1000000000) (-3691525613/5000000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-37460541/10000000000) (37460541/10000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6703432339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (848193939/1250000000) := sin_encl2 _ (2459/1024) (iadd (6703432339/10000000000) (848193939/1250000000) (imul_nn (6744439909/10000000000) (3372271971/5000000000) pt77.2 hd10.1 (by norm_num)) (imul_nx (-4100757/1000000000) (4100757/1000000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2346608963/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-570366477/2500000000) := imul_px (-2346608963/10000000000) (-570366477/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (520504511/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2145780793/10000000000) := imul_nn (520504511/2500000000) (2145780793/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2060313179/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8509334/9765625) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2107376091/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34265683043/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2616521/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2628407/1048576) := imul_nn (2616521/1048576) (2628407/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2561/1024) (5943/1048576) (by norm_num) hx11
  have hc11 : (-2012787989/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1995818213/2500000000) := cos_encl2 _ (2561/1024) (isub (-2012787989/2500000000) (-1995818213/2500000000) (imul_py (-8017276789/10000000000) (-8017148019/10000000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-33875167/10000000000) (33875167/10000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5931359511/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6022334333/10000000000) := sin_encl2 _ (2561/1024) (iadd (5931359511/10000000000) (6022334333/10000000000) (imul_nn (5976798923/10000000000) (5976894921/10000000000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-11359853/2500000000) (11359853/2500000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1213757317/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2362373101/10000000000) := imul_px (-1213757317/5000000000) (-2362373101/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (351036083/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1815802857/10000000000) := imul_nn (351036083/2000000000) (1815802857/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2906869041/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1270236983/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35473197871/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (360814859/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1355733/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1361963/524288) := imul_nn (1355733/524288) (1361963/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1327/512) (3115/524288) (by norm_num) hx12
  have hc12 : (-8557357031/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2123779361/2500000000) := cos_encl2 _ (1327/512) (isub (-8557357031/10000000000) (-2123779361/2500000000) (imul_py (-8526312483/10000000000) (-1065770249/1250000000) pt79.1 hd12.1 (by norm_num)) (imul_px (-7761137/2500000000) (7761137/2500000000) pt79.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5174380761/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52757893/100000000) := sin_encl2 _ (1327/512) (iadd (5174380761/10000000000) (52757893/100000000) (imul_nn (2612519459/5000000000) (5225131143/10000000000) pt79.2 hd12.1 (by norm_num)) (imul_nx (-50658157/10000000000) (50658157/10000000000) pt79.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2470297679/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2405178971/10000000000) := imul_px (-2470297679/10000000000) (-2405178971/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1464995849/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1522990103/10000000000) := imul_nn (1464995849/10000000000) (1522990103/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (3343440403/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (493250743/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (923454843/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37604476003/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2798807/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2811689/1048576) := imul_nn (2798807/1048576) (2811689/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5479/2048) (6441/1048576) (by norm_num) hx13
  have hc13 : (-8959996253/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-111307441/125000000) := cos_encl2 _ (5479/2048) (isub (-8959996253/10000000000) (-111307441/125000000) (imul_py (-4466190013/5000000000) (-8932211507/10000000000) pt80.1 hd13.1 (by norm_num)) (imul_px (-27616227/10000000000) (27616227/10000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2220444043/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4550709271/10000000000) := sin_encl2 _ (5479/2048) (iadd (2220444043/5000000000) (4550709271/10000000000) (imul_nn (4495756269/10000000000) (70247517/156250000) pt80.2 hd13.1 (by norm_num)) (imul_nx (-54868183/10000000000) (54868183/10000000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1242528587/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-19365539/80000000) := imul_px (-1242528587/5000000000) (-19365539/80000000) hp13 hc13 (by norm_num)
  have hi13 : (75452783/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (63107017/500000000) := imul_nn (75452783/625000000) (63107017/500000000) hp13 hs13 (by norm_num)
  have hS13 : (858383229/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1525313569/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4768179781/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38866616343/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14 : (719911/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (723161/262144) := imul_nn (719911/262144) (723161/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5637/2048) (1625/262144) (by norm_num) hx14
  have hc14 : (-2318958223/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1845723519/2000000000) := cos_encl2 _ (5637/2048) (isub (-2318958223/2500000000) (-1845723519/2000000000) (imul_py (-9252314127/10000000000) (-231303409/250000000) pt81.1 hd14.1 (by norm_num)) (imul_px (-4703753/2000000000) (4703753/2000000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1868302841/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3851386607/10000000000) := sin_encl2 _ (5637/2048) (iadd (1868302841/5000000000) (3851386607/10000000000) (imul_nn (237122481/625000000) (3794032593/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_nx (-28677007/5000000000) (28677007/5000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-495814391/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1208059281/5000000000) := imul_px (-495814391/2000000000) (-1208059281/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (978270283/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1029326923/10000000000) := imul_nn (978270283/10000000000) (1029326923/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-810344363/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-890804993/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (39123708531/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19947971633/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15 : (1477275/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1484133/524288) := imul_nn (1477275/524288) (1484133/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (723/256) (3429/524288) (by norm_num) hx15
  have hc15 : (-2380248187/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4739984289/5000000000) := cos_encl2 _ (723/256) (isub (-2380248187/2500000000) (-4739984289/5000000000) (imul_py (-4750291131/5000000000) (-1187547383/1250000000) pt82.1 hd15.1 (by norm_num)) (imul_px (-10205243/5000000000) (10205243/5000000000) pt82.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (76463089/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (636572719/2000000000) := sin_encl2 _ (723/256) (iadd (76463089/250000000) (636572719/2000000000) (imul_nn (780165051/2500000000) (3120726951/10000000000) pt82.2 hd15.1 (by norm_num)) (imul_nx (-15534161/2500000000) (15534161/2500000000) pt82.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2458311151/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-47929487/200000000) := imul_px (-2458311151/10000000000) (-47929487/200000000) hp15 hc15 (by norm_num)
  have hi15 : (773174847/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (821812313/10000000000) := imul_nn (773174847/10000000000) (821812313/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4078999877/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3287279343/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (19948441689/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (40717755579/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1617957801/10000000000) (2039499939/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (8303538853/2000000000) (42562778879/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7374933453/2000000000) (-143788461/40000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6260984801/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (540947723/625000000) := iadd (6260984801/10000000000) (540947723/625000000) (iadd (21567826033/5000000000) (22301139409/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4263829559/10000000000) (-1710412533/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-2035887779/1000000000) (-19636747287/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (2319524541/2000000000) (2465436939/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3045733033/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5340430019/10000000000) := isub (3045733033/10000000000) (5340430019/10000000000) (isub (480403679/312500000) (4234513181/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6260984801/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3045733033/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (1/2) (65/128) (669/640) (4331861/16777216) (6260984801/10000000000) (3045733033/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (669/640) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (669/640) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (759529/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (763159/1048576) := imul_nn (759529/1048576) (763159/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1487/2048) (1815/1048576) (by norm_num) hx2
  have hc2 : (3733181463/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3744679313/5000000000) := cos_encl2 _ (1487/2048) (isub (3733181463/5000000000) (3744679313/5000000000) (imul_nn (3738927587/5000000000) (3738933189/5000000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-1436531/1250000000) (1436531/1250000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (828304699/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3326167351/5000000000) := sin_encl2 _ (1487/2048) (iadd (828304699/1250000000) (3326167351/5000000000) (imul_nn (6639381173/10000000000) (6639391121/10000000000) pt85.2 hd2.1 (by norm_num)) (imul_px (-12943581/10000000000) (12943581/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2625501127/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (66197219/125000000) := imul_nn (2625501127/5000000000) (66197219/125000000) hp2 hc2 (by norm_num)
  have hi2 : (233014649/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (587989011/1250000000) := imul_nn (233014649/500000000) (587989011/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7625501127/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (191197219/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (233014649/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (587989011/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (601995/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (604789/524288) := imul_nn (601995/524288) (604789/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2357/2048) (1397/524288) (by norm_num) hx3
  have hc3 : (253281579/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (64080957/156250000) := cos_encl2 _ (2357/2048) (isub (253281579/625000000) (64080957/156250000) (imul_nn (4076836019/10000000000) (4076850493/10000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-4866151/2000000000) (4866151/2000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2280082661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9142089137/10000000000) := sin_encl2 _ (2357/2048) (iadd (2280082661/2500000000) (9142089137/10000000000) (imul_nn (4565596841/5000000000) (9131226099/10000000000) pt86.2 hd3.1 (by norm_num)) (imul_px (-5431519/5000000000) (5431519/5000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2319718883/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2367818789/10000000000) := imul_nn (2319718883/10000000000) (2367818789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2610311627/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1055637833/2000000000) := imul_nn (2610311627/5000000000) (1055637833/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17570721137/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17663596309/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4940458117/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9982101253/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1519059/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1526317/1048576) := imul_nn (1519059/1048576) (1526317/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1487/1024) (3629/1048576) (by norm_num) hx4
  have hc4 : (574662247/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (609031319/5000000000) := cos_encl2 _ (1487/1024) (isub (574662247/5000000000) (609031319/5000000000) (imul_nn (1183690021/10000000000) (1183697111/10000000000) pt87.1 hd4.1 (by norm_num)) (imul_px (-34365527/10000000000) (34365527/10000000000) pt87.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9925539817/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2483448141/2500000000) := sin_encl2 _ (1487/1024) (iadd (9925539817/10000000000) (2483448141/2500000000) (imul_nn (1241204557/1250000000) (397187837/400000000) pt87.2 hd4.1 (by norm_num)) (imul_px (-4096639/10000000000) (4096639/10000000000) pt87.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (284235927/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (121806293/2000000000) := imul_nn (284235927/5000000000) (121806293/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2454654909/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4966897467/10000000000) := imul_nn (2454654909/5000000000) (4966897467/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18139192991/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9136313887/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3697556513/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (46715621/31250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1763873/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1771999/1048576) := imul_nn (1763873/1048576) (1771999/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3453/2048) (4063/1048576) (by norm_num) hx5
  have hc5 : (-1188330159/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-22226799/200000000) := cos_encl2 _ (3453/2048) (isub (-1188330159/10000000000) (-22226799/200000000) (imul_py (-1149839371/10000000000) (-574915369/5000000000) pt88.1 hd5.1 (by norm_num)) (imul_px (-9622697/2500000000) (9622697/2500000000) pt88.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2482285891/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1987625777/2000000000) := sin_encl2 _ (3453/2048) (iadd (2482285891/2500000000) (1987625777/2000000000) (imul_nn (4966799469/5000000000) (9933673511/10000000000) pt88.2 hd5.1 (by norm_num)) (imul_nx (-2227687/5000000000) (2227687/5000000000) pt88.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-53143761/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4907961/100000000) := imul_px (-53143761/1000000000) (-4907961/100000000) hp5 hc5 (by norm_num)
  have hi5 : (4384963343/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1111117019/2500000000) := imul_nn (4384963343/10000000000) (1111117019/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (17607755381/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8890915837/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3835037879/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4848366699/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (3835/2048) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3853/2048) := imul_nn (3835/2048) (3853/2048) hT hL6 (by norm_num)
  have hd6 := dtrig _ (961/512) (9/2048) (by norm_num) hx6
  have hc6 : (-1527932817/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-185752057/625000000) := cos_encl2 _ (961/512) (isub (-1527932817/5000000000) (-185752057/625000000) (imul_py (-120558553/400000000) (-3013934721/10000000000) pt89.1 hd6.1 (by norm_num)) (imul_px (-41901809/10000000000) (41901809/10000000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9521652329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4774117159/5000000000) := sin_encl2 _ (961/512) (iadd (9521652329/10000000000) (4774117159/5000000000) (imul_nn (1191862161/1250000000) (9534989359/10000000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-13244959/10000000000) (13244959/10000000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1247552331/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-598230441/5000000000) := imul_px (-1247552331/10000000000) (-598230441/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (479145289/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1949025809/5000000000) := imul_nn (479145289/1250000000) (1949025809/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (327204061/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2073171349/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23008351707/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11645759207/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2132743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2142457/1048576) := imul_nn (2132743/1048576) (2142457/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4175/2048) (4857/1048576) (by norm_num) hx7
  have hc7 : (-4550384001/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-558455973/1250000000) := cos_encl2 _ (4175/2048) (isub (-4550384001/10000000000) (-558455973/1250000000) (imul_py (-4509040079/10000000000) (-2254495853/5000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-20671961/5000000000) (20671961/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4452371437/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4473305171/5000000000) := sin_encl2 _ (4175/2048) (iadd (4452371437/5000000000) (4473305171/5000000000) (imul_nn (8925628731/10000000000) (1785144897/2000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-20885857/10000000000) (20885857/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1719884141/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-332626941/2000000000) := imul_px (-1719884141/10000000000) (-332626941/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (51795247/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3381502141/10000000000) := imul_nn (51795247/156250000) (3381502141/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14640318909/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14922236087/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5264649503/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5334604111/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1139627/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1144917/524288) := imul_nn (1139627/524288) (1144917/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2231/1024) (2645/524288) (by norm_num) hx8
  have hc8 : (-1438245053/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5670085713/10000000000) := cos_encl2 _ (2231/1024) (isub (-1438245053/2500000000) (-5670085713/10000000000) (imul_py (-1142313861/2000000000) (-285574831/500000000) pt91.1 hd8.1 (by norm_num)) (imul_px (-41410907/10000000000) (41410907/10000000000) pt91.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1022436237/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8237223373/10000000000) := sin_encl2 _ (2231/1024) (iadd (1022436237/1250000000) (8237223373/10000000000) (imul_nn (1641660881/2000000000) (256512777/312500000) pt91.2 hd8.1 (by norm_num)) (imul_nx (-28814509/10000000000) (28814509/10000000000) pt91.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2033986483/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1972372913/10000000000) := imul_px (-2033986483/10000000000) (-1972372913/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (711321007/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2912299431/10000000000) := imul_nn (711321007/2500000000) (2912299431/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6303166213/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6474931587/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29168531543/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14792659993/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2407981/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2419155/1048576) := imul_nn (2407981/1048576) (2419155/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2357/1024) (5587/1048576) (by norm_num) hx9
  have hc9 : (-1678882013/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-829511651/1250000000) := cos_encl2 _ (2357/1024) (isub (-1678882013/2500000000) (-829511651/1250000000) (imul_py (-1668964503/2500000000) (-417235203/625000000) pt92.1 hd9.1 (by norm_num)) (imul_px (-991751/250000000) (991751/250000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (59277223/80000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7480898887/10000000000) := sin_encl2 _ (2357/1024) (iadd (59277223/80000000) (7480898887/10000000000) (imul_nn (3722611519/5000000000) (1861332181/2500000000) pt92.2 hd9.1 (by norm_num)) (imul_nx (-35570163/10000000000) (35570163/10000000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2238510419/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-271797857/1250000000) := imul_px (-2238510419/10000000000) (-271797857/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2427847481/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (311704269/1250000000) := imul_nn (2427847481/10000000000) (311704269/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (10367822007/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5387740159/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1974773689/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16039477069/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1261701/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1267579/524288) := imul_nn (1261701/524288) (1267579/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1235/512) (2939/524288) (by norm_num) hx10
  have hc10 : (-7492549993/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1854427661/2500000000) := cos_encl2 _ (1235/512) (isub (-7492549993/10000000000) (-1854427661/2500000000) (imul_py (-7455188887/10000000000) (-29820287/40000000) pt93.1 hd10.1 (by norm_num)) (imul_px (-18680553/5000000000) (18680553/5000000000) pt93.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6622948731/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (167665913/250000000) := sin_encl2 _ (1235/512) (iadd (6622948731/10000000000) (167665913/250000000) (imul_nn (3332370133/5000000000) (1332968997/2000000000) pt93.2 hd10.1 (by norm_num)) (imul_nx (-8358307/2000000000) (8358307/2000000000) pt93.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2369353447/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-460773127/2000000000) := imul_px (-2369353447/10000000000) (-460773127/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (514255163/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (212082567/1000000000) := imul_nn (514255163/2500000000) (212082567/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (99980857/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8471614683/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8413349919/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1068743119/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (657077/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (660043/262144) := imul_nn (657077/262144) (660043/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5145/2048) (1483/262144) (by norm_num) hx11
  have hc11 : (-2029298529/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8050462789/10000000000) := cos_encl2 _ (5145/2048) (isub (-2029298529/2500000000) (-8050462789/10000000000) (imul_py (-2020973283/2500000000) (-8083763773/10000000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-4162623/1250000000) (4162623/1250000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2920327881/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5932214297/10000000000) := sin_encl2 _ (5145/2048) (iadd (2920327881/5000000000) (5932214297/10000000000) (imul_nn (5886387931/10000000000) (367905133/625000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-45732169/10000000000) (45732169/10000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1223713551/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-595563909/2500000000) := imul_px (-1223713551/5000000000) (-595563909/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (864169891/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1788630633/10000000000) := imul_nn (864169891/5000000000) (1788630633/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2775520729/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6089359047/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17690869729/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35988410441/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (85115/32768) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (85509/32768) := imul_nn (85115/32768) (85509/32768) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1333/512) (197/32768) (by norm_num) hx12
  have hc12 : (-1077221011/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2138998001/2500000000) := cos_encl2 _ (1333/512) (isub (-1077221011/1250000000) (-2138998001/2500000000) (imul_py (-4293478819/5000000000) (-4293401227/5000000000) pt95.1 hd12.1 (by norm_num)) (imul_px (-616209/200000000) (616209/200000000) pt95.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5073139841/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25882407/50000000) := sin_encl2 _ (1333/512) (iadd (5073139841/10000000000) (25882407/50000000) (imul_nn (640595539/1250000000) (5124856929/10000000000) pt95.2 hd12.1 (by norm_num)) (imul_nx (-51624471/10000000000) (51624471/10000000000) pt95.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-124386843/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2422414073/10000000000) := imul_px (-124386843/500000000) (-2422414073/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (359083007/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (373580591/2500000000) := imul_nn (359083007/2500000000) (373580591/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (1531652299/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1833472487/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18409035743/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7496546561/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1405525/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1412011/524288) := imul_nn (1405525/524288) (1412011/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5503/2048) (3243/524288) (by norm_num) hx13
  have hc13 : (-9011610921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1791423891/2000000000) := cos_encl2 _ (5503/2048) (isub (-9011610921/10000000000) (-1791423891/2000000000) (imul_py (-8984451127/10000000000) (-8984279249/10000000000) pt96.1 hd13.1 (by norm_num)) (imul_px (-13579897/5000000000) (13579897/5000000000) pt96.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4335200847/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4446432061/10000000000) := sin_encl2 _ (5503/2048) (iadd (4335200847/10000000000) (4446432061/10000000000) (imul_nn (2195387227/5000000000) (2195429227/5000000000) pt96.2 hd13.1 (by norm_num)) (imul_nx (-55573607/10000000000) (55573607/10000000000) pt96.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1249686257/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2434970943/10000000000) := imul_px (-1249686257/5000000000) (-2434970943/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (73657107/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (123321903/1000000000) := imul_nn (73657107/625000000) (123321903/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (140983021/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1231974031/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18998292599/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7743190367/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp49 rp50 h1 h2
  have hx14 : (2892273/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2905615/1048576) := imul_nn (2892273/1048576) (2905615/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2831/1024) (6671/1048576) (by norm_num) hx14
  have hc14 : (-2330338669/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4637166087/5000000000) := cos_encl2 _ (2831/1024) (isub (-2330338669/2500000000) (-4637166087/5000000000) (imul_py (-2324484377/2500000000) (-4648874671/5000000000) pt97.1 hd14.1 (by norm_num)) (imul_px (-1463573/625000000) (1463573/625000000) pt97.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (144863273/400000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (934990639/2500000000) := sin_encl2 _ (2831/1024) (iadd (144863273/400000000) (934990639/2500000000) (imul_nn (736146989/2000000000) (920202359/2500000000) pt97.2 hd14.1 (by norm_num)) (imul_nx (-369707/62500000) (369707/62500000) pt97.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-249123817/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-303510871/1250000000) := imul_px (-249123817/1000000000) (-303510871/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (948156209/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (124943447/1250000000) := imul_nn (948156209/10000000000) (124943447/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-963653043/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1196112937/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38944741407/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (39715499411/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15 : (2967863/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2981577/1048576) := imul_nn (2967863/1048576) (2981577/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2905/1024) (6857/1048576) (by norm_num) hx15
  have hc15 : (-9559051361/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2379903269/2500000000) := cos_encl2 _ (2905/1024) (isub (-9559051361/10000000000) (-2379903269/2500000000) (imul_py (-9539434203/10000000000) (-4769615117/5000000000) pt98.1 hd15.1 (by norm_num)) (imul_px (-9808579/5000000000) (9808579/5000000000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (587484011/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1531123749/5000000000) := sin_encl2 _ (2905/1024) (iadd (587484011/2000000000) (1531123749/5000000000) (imul_nn (599960341/2000000000) (374983231/1250000000) pt98.2 hd15.1 (by norm_num)) (imul_nx (-1247633/200000000) (1247633/200000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-308517231/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2406496221/10000000000) := imul_px (-308517231/1250000000) (-2406496221/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (742560669/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (790669353/10000000000) := imul_nn (742560669/10000000000) (790669353/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2197721967/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1801304579/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9921825519/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (10126542191/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp100 rp101 h1 h2
  have hx16 : (3039005/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3052771/1048576) := imul_nn (3039005/1048576) (3052771/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (5949/2048) (6883/1048576) (by norm_num) hx16
  have hc16 : (-6085199/6250000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9705309969/10000000000) := cos_encl2 _ (5949/2048) (isub (-6085199/6250000) (-9705309969/10000000000) (imul_py (-9720918899/10000000000) (-972070947/1000000000) pt99.1 hd16.1 (by norm_num)) (imul_px (-15399501/10000000000) (15399501/10000000000) pt99.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (2282144193/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2409813689/10000000000) := sin_encl2 _ (5949/2048) (iadd (2282144193/10000000000) (2409813689/10000000000) (imul_nn (2345953669/10000000000) (2346004213/10000000000) pt99.2 hd16.1 (by norm_num)) (imul_nx (-15952369/2500000000) (15952369/2500000000) pt99.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2434080761/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2374334727/10000000000) := imul_px (-2434080761/10000000000) (-2374334727/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (139577567/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (60245371/1000000000) := imul_nn (139577567/2500000000) (60245371/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1365904939/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1195388777/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (5030701543/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (20554311237/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp103 rp104 h1 h2
  have hx17 : (3105455/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3119441/1048576) := imul_nn (3105455/1048576) (3119441/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6079/2048) (6993/1048576) (by norm_num) hx17
  have hc17 : (-9861659373/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9838436877/10000000000) := cos_encl2 _ (6079/2048) (isub (-9861659373/10000000000) (-9838436877/10000000000) (imul_py (-197003153/200000000) (-49249693/50000000) pt102.1 hd17.1 (by norm_num)) (imul_px (-11501723/10000000000) (11501723/10000000000) pt102.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (1658913737/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1790334371/10000000000) := sin_encl2 _ (6079/2048) (iadd (1658913737/10000000000) (1790334371/10000000000) (imul_nn (1724604877/10000000000) (1724643231/10000000000) pt102.2 hd17.1 (by norm_num)) (imul_nx (-3284557/500000000) (3284557/500000000) pt102.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2391805149/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-466786741/2000000000) := imul_px (-2391805149/10000000000) (-466786741/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (24596099/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (217110063/5000000000) := imul_nn (24596099/625000000) (217110063/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-2305332461/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-831087759/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5079893741/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (207714213/50000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (4090510063/10000000000) (2305332461/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (42480611409/10000000000) (4361998473/1000000000) hT hI17 (by norm_num)
  have e3 := icmul (-40660687533/10000000000) (-7935374597/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5910433939/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (8553776667/10000000000) := iadd (5910433939/10000000000) (8553776667/10000000000) (iadd (727673773/156250000) (12057662413/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9682396337/10000000000) (-868746423/1000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-207714213/100000000) (-4000416321/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (418133683/625000000) (3690871071/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1468971563/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2696909071/5000000000) := isub (1468971563/5000000000) (2696909071/5000000000) (isub (2579921317/2500000000) (1208395707/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5910433939/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1468971563/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (65/128) (21/20) (4069075/16777216) (5910433939/10000000000) (1468971563/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (333/320) ≤ t) (h4 : t ≤ (669/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (333/320) ≤ t ∧ t ≤ (669/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (94543/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95025/131072) := imul_nn (94543/131072) (95025/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1481/2048) (241/131072) (by norm_num) hx2
  have hc2 : (1497021103/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (469340813/625000000) := cos_encl2 _ (1481/2048) (isub (1497021103/2000000000) (469340813/625000000) (imul_nn (1874318231/2500000000) (7497285599/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-12167409/10000000000) (12167409/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6603658519/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6631239987/10000000000) := sin_encl2 _ (1481/2048) (iadd (6603658519/10000000000) (6631239987/10000000000) (imul_nn (6617443659/10000000000) (6617454847/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-689257/500000000) (689257/500000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2617877153/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5281309223/10000000000) := imul_nn (2617877153/5000000000) (5281309223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5773989/12500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4663672423/10000000000) := imul_nn (5773989/12500000) (4663672423/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7617877153/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15281309223/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5773989/12500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4663672423/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (1198777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1204551/1048576) := imul_nn (1198777/1048576) (1204551/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2347/2048) (2887/1048576) (by norm_num) hx3
  have hc3 : (4096286647/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4146473293/10000000000) := cos_encl2 _ (2347/2048) (isub (4096286647/10000000000) (4146473293/10000000000) (imul_nn (4121372159/10000000000) (4121387781/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-3135689/1250000000) (3135689/1250000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9099829051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1140319759/1250000000) := sin_encl2 _ (2347/2048) (iadd (9099829051/10000000000) (1140319759/1250000000) (imul_nn (4555588147/5000000000) (9111210829/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-11347243/10000000000) (11347243/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (290592631/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (593377231/2500000000) := imul_nn (290592631/1250000000) (593377231/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5164371527/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5221900989/10000000000) := imul_nn (5164371527/10000000000) (5221900989/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8780247677/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17654818147/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9783562727/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2471393353/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1512561/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1519503/1048576) := imul_nn (1512561/1048576) (1519503/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2961/2048) (3471/1048576) (by norm_num) hx4
  have hc4 : (303463131/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (639773459/5000000000) := cos_encl2 _ (2961/2048) (isub (303463131/2500000000) (639773459/5000000000) (imul_nn (249339261/2000000000) (1246703137/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-32843781/10000000000) (32843781/10000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9917801023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2481527267/2500000000) := sin_encl2 _ (2961/2048) (iadd (9917801023/10000000000) (2481527267/2500000000) (imul_nn (1984385573/2000000000) (4960991113/5000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-2063421/5000000000) (2063421/5000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (148480227/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (126576411/2000000000) := imul_nn (148480227/2500000000) (126576411/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4852640063/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (153424823/312500000) := imul_nn (4852640063/10000000000) (153424823/312500000) hp4 hs4 (by norm_num)
  have hS4 : (9077208131/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9143850101/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1463620279/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3698791937/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1756177/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1764335/1048576) := imul_nn (1756177/1048576) (1764335/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1719/1024) (4079/1048576) (by norm_num) hx5
  have hc5 : (-111572687/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-207674109/2000000000) := cos_encl2 _ (1719/1024) (isub (-111572687/1000000000) (-207674109/2000000000) (imul_py (-1077052783/10000000000) (-134630579/1250000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-38674087/10000000000) (38674087/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1242195459/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9946018447/10000000000) := sin_encl2 _ (1719/1024) (iadd (1242195459/1250000000) (9946018447/10000000000) (imul_nn (1242719181/1250000000) (9941828671/10000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-261861/625000000) (261861/625000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-492733809/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-18113643/400000000) := imul_px (-492733809/10000000000) (-18113643/400000000) hp5 hc5 (by norm_num)
  have hi5 : (2166922513/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4392418687/10000000000) := imul_nn (2166922513/5000000000) (4392418687/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17661682453/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17834859127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2371255977/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3837517287/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (1954919/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1963929/1048576) := imul_nn (1954919/1048576) (1963929/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3827/2048) (4505/1048576) (by norm_num) hx6
  have hc6 : (-2975784313/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2893614677/10000000000) := cos_encl2 _ (3827/2048) (isub (-2975784313/10000000000) (-2893614677/10000000000) (imul_py (-1467356519/5000000000) (-11463617/39062500) pt73.1 hd6.1 (by norm_num)) (imul_px (-1642851/400000000) (1642851/400000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2386745547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9572287249/10000000000) := sin_encl2 _ (3827/2048) (iadd (2386745547/2500000000) (9572287249/10000000000) (imul_nn (2389897651/2500000000) (9559678833/10000000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-394013/312500000) (394013/312500000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-74873249/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-71793699/625000000) := imul_px (-74873249/625000000) (-71793699/625000000) hp6 hc6 (by norm_num)
  have hi6 : (1894967347/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3853549429/10000000000) := imul_nn (1894967347/5000000000) (3853549429/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16463710469/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16686159943/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2275998251/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2880141983/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (530713/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (533223/262144) := imul_nn (530713/262144) (533223/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1039/512) (1255/262144) (by norm_num) hx7
  have hc7 : (-4468970051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1095764911/2500000000) := cos_encl2 _ (1039/512) (isub (-4468970051/10000000000) (-1095764911/2500000000) (imul_py (-4426040209/10000000000) (-2212994743/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-21464921/5000000000) (21464921/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8945879499/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8988361113/10000000000) := sin_encl2 _ (1039/512) (iadd (8945879499/10000000000) (8988361113/10000000000) (imul_nn (2241767231/2500000000) (1120896461/1250000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-847577/400000000) (847577/400000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1663628267/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-200878547/1250000000) := imul_px (-1663628267/10000000000) (-200878547/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (819991249/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1673013183/5000000000) := imul_nn (819991249/2500000000) (1673013183/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7400041101/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15079131567/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13019973753/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2638716223/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (2269033/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2279575/1048576) := imul_nn (2269033/1048576) (2279575/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2221/1024) (5271/1048576) (by norm_num) hx8
  have hc8 : (-5672678571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5589526261/10000000000) := cos_encl2 _ (2221/1024) (isub (-5672678571/10000000000) (-5589526261/10000000000) (imul_py (-563113799/1000000000) (-2815533421/5000000000) pt75.1 hd8.1 (by norm_num)) (imul_px (-41540581/10000000000) (41540581/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1647076501/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8292100319/10000000000) := sin_encl2 _ (2221/1024) (iadd (1647076501/2000000000) (8292100319/10000000000) (imul_nn (8263689207/10000000000) (8263793617/10000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-14153351/5000000000) (14153351/5000000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-986638273/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1913017969/10000000000) := imul_px (-986638273/5000000000) (-1913017969/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1409281751/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2884458703/10000000000) := imul_nn (1409281751/5000000000) (2884458703/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1603350707/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6583056799/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (901828469/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29271620933/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (599319/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (602089/262144) := imul_nn (599319/262144) (602089/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4693/2048) (1385/262144) (by norm_num) hx9
  have hc9 : (-6638860603/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-262375067/400000000) := cos_encl2 _ (4693/2048) (isub (-6638860603/10000000000) (-262375067/400000000) (imul_py (-1649791173/2500000000) (-3299536293/5000000000) pt76.1 hd9.1 (by norm_num)) (imul_px (-39695911/10000000000) (39695911/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (373920957/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (301930219/400000000) := sin_encl2 _ (4693/2048) (iadd (373920957/500000000) (301930219/400000000) (imul_nn (60106279/80000000) (375669487/500000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-6973147/2000000000) (6973147/2000000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-5438229/25000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-528166803/2500000000) := imul_px (-5438229/25000000) (-528166803/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (301084457/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2473264271/10000000000) := imul_nn (301084457/1250000000) (2473264271/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1331439257/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5526723193/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3908398333/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7936221301/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (39253/16384) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (39435/16384) := imul_nn (39253/16384) (39435/16384) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2459/1024) (91/16384) (by norm_num) hx10
  have hc10 : (-7420625651/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1469118137/2000000000) := cos_encl2 _ (2459/1024) (isub (-7420625651/10000000000) (-1469118137/2000000000) (imul_py (-738316511/1000000000) (-3691525613/5000000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-37460541/10000000000) (37460541/10000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6703432339/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (848193939/1250000000) := sin_encl2 _ (2459/1024) (iadd (6703432339/10000000000) (848193939/1250000000) (imul_nn (6744439909/10000000000) (3372271971/5000000000) pt77.2 hd10.1 (by norm_num)) (imul_nx (-4100757/1000000000) (4100757/1000000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2304773219/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-280098977/1250000000) := imul_px (-2304773219/10000000000) (-280098977/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (2044899719/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2107525449/10000000000) := imul_nn (2044899719/10000000000) (2107525449/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (8346740837/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (881265457/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33312086383/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33852410653/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11 : (2616521/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2628407/1048576) := imul_nn (2616521/1048576) (2628407/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2561/1024) (5943/1048576) (by norm_num) hx11
  have hc11 : (-2012787989/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1995818213/2500000000) := cos_encl2 _ (2561/1024) (isub (-2012787989/2500000000) (-1995818213/2500000000) (imul_py (-8017276789/10000000000) (-8017148019/10000000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-33875167/10000000000) (33875167/10000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5931359511/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6022334333/10000000000) := sin_encl2 _ (2561/1024) (iadd (5931359511/10000000000) (6022334333/10000000000) (imul_nn (5976798923/10000000000) (5976894921/10000000000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-11359853/2500000000) (11359853/2500000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2382461971/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1159264833/5000000000) := imul_px (-2382461971/10000000000) (-1159264833/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1722605909/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1782103059/10000000000) := imul_nn (1722605909/10000000000) (1782103059/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2982139433/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (811765613/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8758673073/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2227157107/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1598163551/5000000000) (-115557903/400000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18228988333/5000000000) (7449840523/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-26207081681/10000000000) (-12751913163/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7054567883/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4428214357/5000000000) := iadd (7054567883/10000000000) (4428214357/5000000000) (iadd (8315412391/2500000000) (107375797/31250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3103288847/5000000000) (6788389939/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-8769431109/5000000000) (-8484964539/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (18948664999/10000000000) (19603133649/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3573373123/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2689293579/5000000000) := isub (3573373123/10000000000) (2689293579/5000000000) (isub (5794126693/2500000000) (24327252157/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7054567883/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3573373123/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (65/128) (33/64) (669/640) (4964641/16777216) (7054567883/10000000000) (3573373123/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (669/640) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (669/640) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (759529/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (763159/1048576) := imul_nn (759529/1048576) (763159/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1487/2048) (1815/1048576) (by norm_num) hx2
  have hc2 : (3733181463/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3744679313/5000000000) := cos_encl2 _ (1487/2048) (isub (3733181463/5000000000) (3744679313/5000000000) (imul_nn (3738927587/5000000000) (3738933189/5000000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-1436531/1250000000) (1436531/1250000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (828304699/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3326167351/5000000000) := sin_encl2 _ (1487/2048) (iadd (828304699/1250000000) (3326167351/5000000000) (imul_nn (6639381173/10000000000) (6639391121/10000000000) pt85.2 hd2.1 (by norm_num)) (imul_px (-12943581/10000000000) (12943581/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2611322029/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5267177083/10000000000) := imul_nn (2611322029/5000000000) (5267177083/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4635124927/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2339254043/5000000000) := imul_nn (4635124927/10000000000) (2339254043/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7611322029/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15267177083/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4635124927/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2339254043/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (601995/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (604789/524288) := imul_nn (601995/524288) (604789/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2357/2048) (1397/524288) (by norm_num) hx3
  have hc3 : (253281579/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (64080957/156250000) := cos_encl2 _ (2357/2048) (isub (253281579/625000000) (64080957/156250000) (imul_nn (4076836019/10000000000) (4076850493/10000000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-4866151/2000000000) (4866151/2000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2280082661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9142089137/10000000000) := sin_encl2 _ (2357/2048) (iadd (2280082661/2500000000) (9142089137/10000000000) (imul_nn (4565596841/5000000000) (9131226099/10000000000) pt86.2 hd3.1 (by norm_num)) (imul_px (-5431519/5000000000) (5431519/5000000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2299894061/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2347583019/10000000000) := imul_nn (2299894061/10000000000) (2347583019/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5176006673/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5233080889/10000000000) := imul_nn (5176006673/10000000000) (5233080889/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17522538119/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8807380051/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (24527829/25000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (396463559/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1519059/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1526317/1048576) := imul_nn (1519059/1048576) (1526317/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1487/1024) (3629/1048576) (by norm_num) hx4
  have hc4 : (574662247/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (609031319/5000000000) := cos_encl2 _ (1487/1024) (isub (574662247/5000000000) (609031319/5000000000) (imul_nn (1183690021/10000000000) (1183697111/10000000000) pt87.1 hd4.1 (by norm_num)) (imul_px (-34365527/10000000000) (34365527/10000000000) pt87.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9925539817/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2483448141/2500000000) := sin_encl2 _ (1487/1024) (iadd (9925539817/10000000000) (2483448141/2500000000) (imul_nn (1241204557/1250000000) (397187837/400000000) pt87.2 hd4.1 (by norm_num)) (imul_px (-4096639/10000000000) (4096639/10000000000) pt87.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (562348253/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (301235529/5000000000) := imul_nn (562348253/10000000000) (301235529/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2428213273/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4913394703/10000000000) := imul_nn (2428213273/5000000000) (4913394703/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4521221593/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (455430779/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7333779073/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7412491839/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1763873/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1771999/1048576) := imul_nn (1763873/1048576) (1771999/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3453/2048) (4063/1048576) (by norm_num) hx5
  have hc5 : (-1188330159/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-22226799/200000000) := cos_encl2 _ (3453/2048) (isub (-1188330159/10000000000) (-22226799/200000000) (imul_py (-1149839371/10000000000) (-574915369/5000000000) pt88.1 hd5.1 (by norm_num)) (imul_px (-9622697/2500000000) (9622697/2500000000) pt88.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2482285891/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1987625777/2000000000) := sin_encl2 _ (3453/2048) (iadd (2482285891/2500000000) (1987625777/2000000000) (imul_nn (4966799469/5000000000) (9933673511/10000000000) pt88.2 hd5.1 (by norm_num)) (imul_nx (-2227687/5000000000) (2227687/5000000000) pt88.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-524797297/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-121165893/2500000000) := imul_px (-524797297/10000000000) (-121165893/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2165086477/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4388934453/10000000000) := imul_nn (2165086477/5000000000) (4388934453/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (702403563/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4433141897/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (189977311/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19213918131/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (3835/2048) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3853/2048) := imul_nn (3835/2048) (3853/2048) hT hL6 (by norm_num)
  have hd6 := dtrig _ (961/512) (9/2048) (by norm_num) hx6
  have hc6 : (-1527932817/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-185752057/625000000) := cos_encl2 _ (961/512) (isub (-1527932817/5000000000) (-185752057/625000000) (imul_py (-120558553/400000000) (-3013934721/10000000000) pt89.1 hd6.1 (by norm_num)) (imul_px (-41901809/10000000000) (41901809/10000000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9521652329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4774117159/5000000000) := sin_encl2 _ (961/512) (iadd (9521652329/10000000000) (4774117159/5000000000) (imul_nn (1191862161/1250000000) (9534989359/10000000000) pt89.2 hd6.1 (by norm_num)) (imul_nx (-13244959/10000000000) (13244959/10000000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1230210603/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1179829439/10000000000) := imul_px (-1230210603/10000000000) (-1179829439/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3779879317/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (960966589/2500000000) := imul_nn (3779879317/10000000000) (960966589/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2041234809/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16552738149/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22777610417/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23057784487/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (2132743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2142457/1048576) := imul_nn (2132743/1048576) (2142457/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4175/2048) (4857/1048576) (by norm_num) hx7
  have hc7 : (-4550384001/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-558455973/1250000000) := cos_encl2 _ (4175/2048) (isub (-4550384001/10000000000) (-558455973/1250000000) (imul_py (-4509040079/10000000000) (-2254495853/5000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-20671961/5000000000) (20671961/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4452371437/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4473305171/5000000000) := sin_encl2 _ (4175/2048) (iadd (4452371437/5000000000) (4473305171/5000000000) (imul_nn (8925628731/10000000000) (1785144897/2000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-20885857/10000000000) (20885857/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1693935597/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1638042223/10000000000) := imul_px (-1693935597/10000000000) (-1638042223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (816220611/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (666096827/2000000000) := imul_nn (816220611/2500000000) (666096827/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (117087543/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7457347963/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26042492861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13194134311/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (1139627/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1144917/524288) := imul_nn (1139627/524288) (1144917/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2231/1024) (2645/524288) (by norm_num) hx8
  have hc8 : (-1438245053/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5670085713/10000000000) := cos_encl2 _ (2231/1024) (isub (-1438245053/2500000000) (-5670085713/10000000000) (imul_py (-1142313861/2000000000) (-285574831/500000000) pt91.1 hd8.1 (by norm_num)) (imul_px (-41410907/10000000000) (41410907/10000000000) pt91.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1022436237/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8237223373/10000000000) := sin_encl2 _ (2231/1024) (iadd (1022436237/1250000000) (8237223373/10000000000) (imul_nn (1641660881/2000000000) (256512777/312500000) pt91.2 hd8.1 (by norm_num)) (imul_nx (-28814509/10000000000) (28814509/10000000000) pt91.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2001209971/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1940589479/10000000000) := imul_px (-2001209971/10000000000) (-1940589479/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2799434231/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (358171177/1250000000) := imul_nn (2799434231/10000000000) (358171177/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1579341613/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12974106447/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7210481773/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14626819019/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (2407981/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2419155/1048576) := imul_nn (2407981/1048576) (2419155/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2357/1024) (5587/1048576) (by norm_num) hx9
  have hc9 : (-1678882013/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-829511651/1250000000) := cos_encl2 _ (2357/1024) (isub (-1678882013/2500000000) (-829511651/1250000000) (imul_py (-1668964503/2500000000) (-417235203/625000000) pt92.1 hd9.1 (by norm_num)) (imul_px (-991751/250000000) (991751/250000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (59277223/80000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7480898887/10000000000) := sin_encl2 _ (2357/1024) (iadd (59277223/80000000) (7480898887/10000000000) (imul_nn (3722611519/5000000000) (1861332181/2500000000) pt92.2 hd9.1 (by norm_num)) (imul_nx (-35570163/10000000000) (35570163/10000000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1100206243/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-267172043/1250000000) := imul_px (-1100206243/5000000000) (-267172043/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1193263587/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1225597093/5000000000) := imul_nn (1193263587/5000000000) (1225597093/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5217160209/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10836730103/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15614227133/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (990776007/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (1261701/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1267579/524288) := imul_nn (1261701/524288) (1267579/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1235/512) (2939/524288) (by norm_num) hx10
  have hc10 : (-7492549993/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1854427661/2500000000) := cos_encl2 _ (1235/512) (isub (-7492549993/10000000000) (-1854427661/2500000000) (imul_py (-7455188887/10000000000) (-29820287/40000000) pt93.1 hd10.1 (by norm_num)) (imul_px (-18680553/5000000000) (18680553/5000000000) pt93.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6622948731/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (167665913/250000000) := sin_encl2 _ (1235/512) (iadd (6622948731/10000000000) (167665913/250000000) (imul_nn (3332370133/5000000000) (1332968997/2000000000) pt93.2 hd10.1 (by norm_num)) (imul_nx (-8358307/2000000000) (8358307/2000000000) pt93.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-581778053/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-11313961/50000000) := imul_px (-581778053/2500000000) (-11313961/50000000) hp10 hc10 (by norm_num)
  have hi10 : (1010173991/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (208301523/1000000000) := imul_nn (1010173991/5000000000) (208301523/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (4053604103/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8573937903/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4156100281/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16893923727/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11 : (657077/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (660043/262144) := imul_nn (657077/262144) (660043/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5145/2048) (1483/262144) (by norm_num) hx11
  have hc11 : (-2029298529/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8050462789/10000000000) := cos_encl2 _ (5145/2048) (isub (-2029298529/2500000000) (-8050462789/10000000000) (imul_py (-2020973283/2500000000) (-8083763773/10000000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-4162623/1250000000) (4162623/1250000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2920327881/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5932214297/10000000000) := sin_encl2 _ (5145/2048) (iadd (2920327881/5000000000) (5932214297/10000000000) (imul_nn (5886387931/10000000000) (367905133/625000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-45732169/10000000000) (45732169/10000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2402004881/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1461277/6250000) := imul_px (-2402004881/10000000000) (-1461277/6250000) hp11 hc11 (by norm_num)
  have hi11 : (1696263413/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1755435129/10000000000) := imul_nn (1696263413/10000000000) (1755435129/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (228208133/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6235894703/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34945065661/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35543282583/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12 : (85115/32768) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (85509/32768) := imul_nn (85115/32768) (85509/32768) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1333/512) (197/32768) (by norm_num) hx12
  have hc12 : (-1077221011/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2138998001/2500000000) := cos_encl2 _ (1333/512) (isub (-1077221011/1250000000) (-2138998001/2500000000) (imul_py (-4293478819/5000000000) (-4293401227/5000000000) pt95.1 hd12.1 (by norm_num)) (imul_px (-616209/200000000) (616209/200000000) pt95.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5073139841/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25882407/50000000) := sin_encl2 _ (1333/512) (iadd (5073139841/10000000000) (25882407/50000000) (imul_nn (640595539/1250000000) (5124856929/10000000000) pt95.2 hd12.1 (by norm_num)) (imul_nx (-51624471/10000000000) (51624471/10000000000) pt95.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-609976747/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-593960109/2500000000) := imul_px (-609976747/2500000000) (-593960109/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (11005601/78125000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (183199017/1250000000) := imul_nn (11005601/78125000) (183199017/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (3265296337/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3860054267/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36353782589/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37008874719/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-94993523/500000000) (-1581627913/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (19000531681/5000000000) (7771863691/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1829930241/625000000) (-1781880327/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3411154523/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (876760531/1000000000) := iadd (3411154523/5000000000) (876760531/1000000000) (iadd (18050596451/5000000000) (18638845271/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3413255077/10000000000) (4053056981/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9107652763/5000000000) (-17608863441/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (33016803/19531250) (549597051/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1717506443/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5363759371/10000000000) := isub (1717506443/5000000000) (5363759371/10000000000) (isub (10511059259/5000000000) (22268362507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3411154523/5000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1717506443/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (65/128) (33/64) (21/20) (1187513/4194304) (3411154523/5000000000) (1717506443/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  rcases le_total t (333/320) with g1 | g1
  · 
    rcases le_total σ (65/128) with g2 | g2
    · 
      rcases le_total t (663/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (663/640) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (65/128) with g5 | g5
    · 
      rcases le_total t (669/640) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (669/640) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (33/32) ≤ |s.im| → |s.im| ≤ (21/20) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c30
end EM

#print axioms EM.RB_T120_c30.zeta_ne_zero_rect
