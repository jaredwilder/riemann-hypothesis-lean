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

namespace RB_T120_c38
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

theorem pt0 : ((7455129509/10000000000) ≤ Real.cos (747/1024) ∧ Real.cos (747/1024) ≤ (745512951/1000000000)) ∧ ((6664911401/10000000000) ≤ Real.sin (747/1024) ∧ Real.sin (747/1024) ≤ (3332455701/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4027747251/10000000000) ≤ Real.cos (37/32) ∧ Real.cos (37/32) ≤ (1006936813/2500000000)) ∧ ((9152991427/10000000000) ≤ Real.sin (37/32) ∧ Real.sin (37/32) ≤ (2288247857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1115791201/10000000000) ≤ Real.cos (747/512) ∧ Real.cos (747/512) ≤ (557895601/5000000000)) ∧ ((4968777767/5000000000) ≤ Real.sin (747/512) ∧ Real.sin (747/512) ≤ (1987511107/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-306852579/2500000000) ≤ Real.cos (3469/2048) ∧ Real.cos (3469/2048) ≤ (-245482063/2000000000)) ∧ ((2481096833/2500000000) ≤ Real.sin (3469/2048) ∧ Real.sin (3469/2048) ≤ (9924387333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2295825931/5000000000) ≤ Real.cos (2097/1024) ∧ Real.cos (2097/1024) ≤ (-4591651861/10000000000)) ∧ ((8883509057/10000000000) ≤ Real.sin (2097/1024) ∧ Real.sin (2097/1024) ≤ (4441754529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-5791455927/10000000000) ≤ Real.cos (2241/1024) ∧ Real.cos (2241/1024) ≤ (-2895727963/5000000000)) ∧ ((4076120651/5000000000) ≤ Real.sin (2241/1024) ∧ Real.sin (2241/1024) ≤ (8152241303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3375924711/5000000000) ≤ Real.cos (4735/2048) ∧ Real.cos (4735/2048) ≤ (-6751849421/10000000000)) ∧ ((3688242447/5000000000) ≤ Real.sin (4735/2048) ∧ Real.sin (4735/2048) ≤ (1475296979/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8149489917/10000000000) ≤ Real.cos (323/128) ∧ Real.cos (323/128) ≤ (-2037372479/2500000000)) ∧ ((2897663459/5000000000) ≤ Real.sin (323/128) ∧ Real.sin (323/128) ≤ (5795326919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8643969471/10000000000) ≤ Real.cos (5355/2048) ∧ Real.cos (5355/2048) ≤ (-864396947/1000000000)) ∧ ((628512527/1250000000) ≤ Real.sin (5355/2048) ∧ Real.sin (5355/2048) ≤ (5028100217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-934391601/1000000000) ≤ Real.cos (711/256) ∧ Real.cos (711/256) ≤ (-9343916009/10000000000)) ∧ ((445309471/1250000000) ≤ Real.sin (711/256) ∧ Real.sin (711/256) ≤ (3562475769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9749918001/10000000000) ≤ Real.cos (5975/2048) ∧ Real.cos (5975/2048) ≤ (-4874959/5000000)) ∧ ((2222408373/10000000000) ≤ Real.sin (5975/2048) ∧ Real.sin (5975/2048) ≤ (1111204187/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4936018993/5000000000) ≤ Real.cos (3053/1024) ∧ Real.cos (3053/1024) ≤ (-1974407597/2000000000)) ∧ ((9966479/62500000) ≤ Real.sin (3053/1024) ∧ Real.sin (3053/1024) ≤ (1594636641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1989990603/2000000000) ≤ Real.cos (6229/2048) ∧ Real.cos (6229/2048) ≤ (-4974976507/5000000000)) ∧ ((499608601/5000000000) ≤ Real.sin (6229/2048) ∧ Real.sin (6229/2048) ≤ (999217203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((3983007073/10000000000) ≤ Real.cos (1189/1024) ∧ Real.cos (1189/1024) ≤ (1991503537/5000000000)) ∧ ((2293137243/2500000000) ≤ Real.sin (1189/1024) ∧ Real.sin (1189/1024) ≤ (9172548973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1052688959/10000000000) ≤ Real.cos (3001/2048) ∧ Real.cos (3001/2048) ≤ (3289653/31250000)) ∧ ((497221897/500000000) ≤ Real.sin (3001/2048) ∧ Real.sin (3001/2048) ≤ (9944437941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-162508141/1250000000) ≤ Real.cos (871/512) ∧ Real.cos (871/512) ≤ (-1300065127/10000000000)) ∧ ((9915131399/10000000000) ≤ Real.sin (871/512) ∧ Real.sin (871/512) ≤ (49575657/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4673868449/10000000000) ≤ Real.cos (4213/2048) ∧ Real.cos (4213/2048) ≤ (-146058389/312500000)) ∧ ((8840529041/10000000000) ≤ Real.sin (4213/2048) ∧ Real.sin (4213/2048) ≤ (4420264521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-5870790237/10000000000) ≤ Real.cos (2251/1024) ∧ Real.cos (2251/1024) ≤ (-1467697559/2500000000)) ∧ ((252978009/312500000) ≤ Real.sin (2251/1024) ∧ Real.sin (2251/1024) ≤ (8095296289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3415348961/5000000000) ≤ Real.cos (4757/2048) ∧ Real.cos (4757/2048) ≤ (-6830697921/10000000000)) ∧ ((7303531057/10000000000) ≤ Real.sin (4757/2048) ∧ Real.sin (4757/2048) ≤ (3651765529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-151996437/200000000) ≤ Real.cos (4985/2048) ∧ Real.cos (4985/2048) ≤ (-7599821849/10000000000)) ∧ ((6499439041/10000000000) ≤ Real.sin (4985/2048) ∧ Real.sin (4985/2048) ≤ (3249719521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1026757359/1250000000) ≤ Real.cos (5191/2048) ∧ Real.cos (5191/2048) ≤ (-8214058871/10000000000)) ∧ ((5703440791/10000000000) ≤ Real.sin (5191/2048) ∧ Real.sin (5191/2048) ≤ (712930099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-9088961729/10000000000) ≤ Real.cos (5553/2048) ∧ Real.cos (5553/2048) ≤ (-142015027/156250000)) ∧ ((2085112389/5000000000) ≤ Real.sin (5553/2048) ∧ Real.sin (5553/2048) ≤ (4170224779/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (21/20) ≤ t) (h4 : t ≤ (135/128)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (135/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (383349/524288) := imul_nn (381579/524288) (383349/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (747/1024) (885/524288) (by norm_num) hx2
  have hc2 : (1860967123/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1493275981/2000000000) := cos_encl2 _ (747/1024) (isub (1860967123/2500000000) (1493275981/2000000000) (imul_nn (7455118887/10000000000) (745512951/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2250079/2000000000) (2250079/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6652317619/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (834686961/1250000000) := sin_encl2 _ (747/1024) (iadd (6652317619/10000000000) (834686961/1250000000) (imul_nn (1332980381/2000000000) (3332455701/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6292143/5000000000) (6292143/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (327198887/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5279529107/10000000000) := imul_nn (327198887/625000000) (5279529107/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (584811761/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1180425899/2500000000) := imul_nn (584811761/1250000000) (1180425899/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (952198887/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15279529107/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (584811761/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1180425899/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1215255/1048576) := imul_nn (1209577/1048576) (1215255/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (37/32) (2839/1048576) (by norm_num) hx3
  have hc3 : (2001475467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2026264403/5000000000) := cos_encl2 _ (37/32) (isub (2001475467/5000000000) (2026264403/5000000000) (imul_nn (503466561/1250000000) (1006936813/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12390777/5000000000) (12390777/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285513207/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9163896479/10000000000) := sin_encl2 _ (37/32) (iadd (2285513207/2500000000) (9163896479/10000000000) (imul_nn (9152957879/10000000000) (2288247857/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10905051/10000000000) (10905051/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2291353191/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3655827/15625000) := imul_nn (2291353191/10000000000) (3655827/15625000) hp3 hc3 (by norm_num)
  have hi3 : (261652869/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5290779643/10000000000) := imul_nn (261652869/500000000) (5290779643/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17526535383/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17619258387/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2477887867/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10012483239/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (381579/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (383349/262144) := imul_nn (381579/262144) (383349/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (747/512) (885/262144) (by norm_num) hx4
  have hc4 : (16909931/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (57467023/500000000) := cos_encl2 _ (747/512) (isub (16909931/156250000) (57467023/500000000) (imul_nn (557892421/5000000000) (557895601/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16774629/5000000000) (16774629/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933731983/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4970661227/5000000000) := sin_encl2 _ (747/512) (iadd (9933731983/10000000000) (4970661227/5000000000) (imul_nn (4968749451/5000000000) (1987511107/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3766919/10000000000) (3766919/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (535288747/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (17958449/312500000) := imul_nn (535288747/10000000000) (17958449/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4913361777/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4970662413/10000000000) := imul_nn (4913361777/10000000000) (4970662413/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1806182413/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3638785751/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2964982649/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3745786413/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (885999/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (890129/524288) := imul_nn (885999/524288) (890129/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3469/2048) (2065/524288) (by norm_num) hx5
  have hc5 : (-316624813/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-594155929/5000000000) := cos_encl2 _ (3469/2048) (isub (-316624813/2500000000) (-594155929/5000000000) (imul_py (-306852579/2500000000) (-613700397/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4886117/1250000000) (4886117/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9919475981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1241152713/1250000000) := sin_encl2 _ (3469/2048) (iadd (9919475981/10000000000) (1241152713/1250000000) (imul_nn (620269397/625000000) (9924387333/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4834371/10000000000) (4834371/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-553121/9765625) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-26239443/500000000) := imul_px (-553121/9765625) (-26239443/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4380693891/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2220242331/5000000000) := imul_nn (4380693891/10000000000) (2220242331/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8747714113/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3533827979/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (600175223/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9711815157/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1972735/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1981953/1048576) := imul_nn (1972735/1048576) (1981953/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1931/1024) (4609/1048576) (by norm_num) hx6
  have hc6 : (-3139442803/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-152791359/500000000) := cos_encl2 _ (1931/1024) (isub (-3139442803/10000000000) (-152791359/500000000) (imul_py (-1548824977/5000000000) (-3097620029/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41792849/10000000000) (41792849/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9494423983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4760873591/5000000000) := sin_encl2 _ (1931/1024) (iadd (9494423983/10000000000) (4760873591/5000000000) (imul_nn (9508039657/10000000000) (2377032877/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6807837/5000000000) (6807837/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1281672579/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1230194211/10000000000) := imul_px (-1281672579/10000000000) (-1230194211/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3822200909/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1943619143/5000000000) := imul_nn (3822200909/10000000000) (1943619143/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16213755647/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4109736421/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4605561609/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (116554343/50000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (267807/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (269025/131072) := imul_nn (267807/131072) (269025/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2097/1024) (609/131072) (by norm_num) hx7
  have hc7 : (-2316463661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2275163419/5000000000) := cos_encl2 _ (2097/1024) (isub (-2316463661/5000000000) (-2275163419/5000000000) (imul_py (-2295825931/5000000000) (-2295801149/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2063773/500000000) (2063773/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8862078969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1113105407/1250000000) := sin_encl2 _ (2097/1024) (iadd (8862078969/10000000000) (1113105407/1250000000) (imul_nn (8883413167/10000000000) (4441754529/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10667099/5000000000) (10667099/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-437770649/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2646739/15625000) := imul_px (-437770649/2500000000) (-2646739/15625000) hp7 hc7 (by norm_num)
  have hi7 : (659802733/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3365715661/10000000000) := imul_nn (659802733/2000000000) (3365715661/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14462673051/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3686258181/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2632682171/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26676584261/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2300093/1048576) := imul_nn (2289475/1048576) (2300093/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2241/1024) (5309/1048576) (by norm_num) hx8
  have hc8 : (-5832731189/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5750106433/10000000000) := cos_encl2 _ (2241/1024) (isub (-5832731189/10000000000) (-5750106433/10000000000) (imul_py (-5791455927/10000000000) (-1158276339/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20637631/5000000000) (20637631/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (406140717/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (327262551/400000000) := sin_encl2 _ (2241/1024) (iadd (406140717/500000000) (327262551/400000000) (imul_nn (2038034203/2500000000) (8152241303/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3665309/1250000000) (3665309/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2062182723/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-400041719/2000000000) := imul_px (-2062182723/10000000000) (-400041719/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (28255691/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2892620783/10000000000) := imul_nn (28255691/100000000) (2892620783/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1550061291/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12744824129/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2915239081/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7392301261/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2418685/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2429955/1048576) := imul_nn (2418685/1048576) (2429955/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4735/2048) (5635/1048576) (by norm_num) hx9
  have hc9 : (-6791490319/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6712111029/10000000000) := cos_encl2 _ (4735/2048) (isub (-6791490319/10000000000) (-6712111029/10000000000) (imul_py (-3375924711/5000000000) (-3375875963/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-39640897/10000000000) (39640897/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1468018849/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7412769029/10000000000) := sin_encl2 _ (4735/2048) (iadd (1468018849/2000000000) (7412769029/10000000000) (imul_nn (7376378379/10000000000) (1475296979/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-18142067/5000000000) (18142067/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1131915593/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1099645431/5000000000) := imul_px (-1131915593/5000000000) (-1099645431/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (481011179/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (617731047/2500000000) := imul_nn (481011179/2000000000) (617731047/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5068329571/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10545533267/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6311489341/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2002508077/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2535157/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2546955/1048576) := imul_nn (2535157/1048576) (2546955/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4963/2048) (5899/1048576) (by norm_num) hx10
  have hc10 : (-7566587729/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7492426149/10000000000) := cos_encl2 _ (4963/2048) (isub (-7566587729/10000000000) (-7492426149/10000000000) (imul_py (-1505913303/2000000000) (-7529447363/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18510607/5000000000) (18510607/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (326911889/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6623060457/10000000000) := sin_encl2 _ (4963/2048) (iadd (326911889/500000000) (6623060457/10000000000) (imul_nn (131611941/200000000) (6580701187/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-4235927/1000000000) (4235927/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1196383123/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2327071513/10000000000) := imul_px (-1196383123/5000000000) (-2327071513/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2030710291/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1047198293/5000000000) := imul_nn (2030710291/10000000000) (1047198293/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (241996653/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4109230877/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8397039249/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (17067262909/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1320047/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1325969/524288) := imul_nn (1320047/524288) (1325969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (323/128) (2961/524288) (by norm_num) hx11
  have hc11 : (-8182219949/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1623325983/2000000000) := cos_encl2 _ (323/128) (isub (-8182219949/10000000000) (-1623325983/2000000000) (imul_py (-8149489917/10000000000) (-8149359947/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2045627/625000000) (2045627/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (114984179/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2920676231/5000000000) := sin_encl2 _ (323/128) (iadd (114984179/200000000) (2920676231/5000000000) (imul_nn (5795234493/10000000000) (5795326919/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46025543/10000000000) (46025543/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2467033137/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-480367101/2000000000) := imul_px (-2467033137/10000000000) (-480367101/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (850639633/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (440308687/2500000000) := imul_nn (850639633/5000000000) (440308687/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (5276859759/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5816626249/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17644718131/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17947880283/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (683853/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (687027/262144) := imul_nn (683853/262144) (687027/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5355/2048) (1587/262144) (by norm_num) hx12
  have hc12 : (-8674409211/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8613371329/10000000000) := cos_encl2 _ (5355/2048) (isub (-8674409211/10000000000) (-8613371329/10000000000) (imul_py (-8643969471/10000000000) (-8643811069/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1521987/500000000) (1521987/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (621959767/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5080430157/10000000000) := sin_encl2 _ (5355/2048) (iadd (621959767/1250000000) (5080430157/10000000000) (imul_nn (1257002019/2500000000) (5028100217/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2616497/500000000) (2616497/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2504087753/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1219329793/5000000000) := imul_px (-2504087753/10000000000) (-1219329793/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (352184549/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (733297371/5000000000) := imul_nn (352184549/2500000000) (733297371/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1386386003/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3377966663/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (18349087229/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9340588827/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2824021/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2836651/1048576) := imul_nn (2824021/1048576) (2836651/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (691/256) (6315/1048576) (by norm_num) hx13
  have hc13 : (-113289513/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-450571729/500000000) := cos_encl2 _ (691/256) (isub (-113289513/125000000) (-450571729/500000000) (imul_py (-9037379757/10000000000) (-9037215863/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-25781283/10000000000) (25781283/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264147233/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4335287759/10000000000) := sin_encl2 _ (691/256) (iadd (264147233/625000000) (4335287759/10000000000) (imul_nn (2140391463/5000000000) (4280860561/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27213599/5000000000) (27213599/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2513669953/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2449736377/10000000000) := imul_px (-2513669953/10000000000) (-2449736377/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1148924433/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1202393131/10000000000) := imul_nn (1148924433/10000000000) (1202393131/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (259102053/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (464115143/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37847098891/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38564748439/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1452807/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1459449/524288) := imul_nn (1452807/524288) (1459449/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (711/256) (3321/524288) (by norm_num) hx14
  have hc14 : (-4683240909/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4660581373/5000000000) := cos_encl2 _ (711/256) (isub (-4683240909/5000000000) (-4660581373/5000000000) (imul_py (-934391601/1000000000) (-4671864277/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1410363/625000000) (1410363/625000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (700643417/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1810831491/5000000000) := sin_encl2 _ (711/256) (iadd (700643417/2000000000) (1810831491/5000000000) (imul_nn (1781202149/5000000000) (3562475769/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-59187213/10000000000) (59187213/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-78228091/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2440347549/10000000000) := imul_px (-78228091/312500000) (-2440347549/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (917167467/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (241982667/2500000000) := imul_nn (917167467/10000000000) (241982667/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2244196859/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1512117263/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (19382133179/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (39532679107/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (2981177/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2994887/1048576) := imul_nn (2981177/1048576) (2994887/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1459/512) (6855/1048576) (by norm_num) hx15
  have hc15 : (-9595566837/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2389431471/2500000000) := cos_encl2 _ (1459/512) (isub (-9595566837/10000000000) (-2389431471/2500000000) (imul_py (-2394187171/2500000000) (-9576544037/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-18818153/10000000000) (18818153/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (43997693/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2941128657/10000000000) := sin_encl2 _ (1459/512) (iadd (43997693/156250000) (2941128657/10000000000) (imul_nn (719614937/2500000000) (2878521261/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-15651849/2500000000) (15651849/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2477566109/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2416130891/10000000000) := imul_px (-2477566109/10000000000) (-2416130891/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (142365829/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (151879317/2000000000) := imul_nn (142365829/2000000000) (151879317/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-590220371/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1964124077/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (39476095503/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (10073018923/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1526069/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1533131/524288) := imul_nn (1526069/524288) (1533131/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (5975/2048) (3531/524288) (by norm_num) hx16
  have hc16 : (-610305349/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9734729297/10000000000) := cos_encl2 _ (5975/2048) (isub (-610305349/625000000) (-9734729297/10000000000) (imul_py (-9749918001/10000000000) (-121871211/125000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14967583/10000000000) (14967583/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1078346877/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (228807259/1000000000) := sin_encl2 _ (5975/2048) (iadd (1078346877/5000000000) (228807259/1000000000) (imul_nn (222235797/1000000000) (1111204187/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8208027/1250000000) (8208027/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2441222561/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-476306391/2000000000) := imul_px (-2441222561/10000000000) (-476306391/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (263809857/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (572018421/10000000000) := imul_nn (263809857/5000000000) (572018421/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7162985529/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6309780109/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (40003715217/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (40864094113/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (779809/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (783327/262144) := imul_nn (779809/262144) (783327/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3053/1024) (1759/262144) (by norm_num) hx17
  have hc17 : (-4941369041/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1972223129/2000000000) := cos_encl2 _ (3053/1024) (isub (-4941369041/5000000000) (-1972223129/2000000000) (imul_py (-4936018993/5000000000) (-9871815741/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-167189/156250000) (167189/156250000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (764179423/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (332175707/2000000000) := sin_encl2 _ (3053/1024) (iadd (764179423/5000000000) (332175707/2000000000) (imul_nn (79730037/500000000) (1594636641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33120947/5000000000) (33120947/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-239691749/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-23393137/100000000) := imul_px (-239691749/1000000000) (-23393137/100000000) hp17 hc17 (by norm_num)
  have hi17 : (362566561/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (80564491/2000000000) := imul_nn (362566561/10000000000) (80564491/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-9559903019/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8649093809/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (20183140889/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (5158364571/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (397747/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (399565/131072) := imul_nn (397747/131072) (399565/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6229/2048) (909/131072) (by norm_num) hx18
  have hc18 : (-4978441353/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9942784047/10000000000) := cos_encl2 _ (6229/2048) (isub (-4978441353/5000000000) (-9942784047/10000000000) (imul_py (-1989990603/2000000000) (-4974856869/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-6929691/10000000000) (6929691/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (930189057/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (534110659/5000000000) := sin_encl2 _ (6229/2048) (iadd (930189057/10000000000) (534110659/5000000000) (imul_nn (249798293/2500000000) (999217203/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13800823/2000000000) (13800823/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-469372221/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2291208841/10000000000) := imul_px (-469372221/2000000000) (-2291208841/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (8574087/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (62945581/2500000000) := imul_nn (8574087/400000000) (62945581/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-2976691031/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-218806053/200000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (40580633953/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (10379674723/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3241841/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3256463/1048576) := imul_nn (3241841/1048576) (3256463/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3173/1024) (7311/1048576) (by norm_num) hx19
  have hc19 : (-4996884027/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9987536463/10000000000) := cos_encl2 _ (3173/1024) (isub (-4996884027/5000000000) (-9987536463/10000000000) (imul_py (-124884671/125000000) (-9990530837/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-1497187/5000000000) (1497187/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (179898521/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (124781271/2500000000) := sin_encl2 _ (3173/1024) (iadd (179898521/5000000000) (124781271/2500000000) (imul_nn (429455843/10000000000) (429466283/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-69658801/10000000000) (69658801/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2292729229/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2239190299/10000000000) := imul_px (-2292729229/10000000000) (-2239190299/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (40332971/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (28626807/2500000000) := imul_nn (40332971/5000000000) (28626807/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-14199493353/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-13179492949/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8132259979/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1040830153/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (1297356337/2000000000) (7099746677/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (42694364889/10000000000) (137218819/31250000) hT hI19 (by norm_num)
  have e3 := icmul (-43561855351/10000000000) (-42544615681/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (5619291223/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (2116288269/2500000000) := iadd (5619291223/10000000000) (2116288269/2500000000) (iadd (24590573287/5000000000) (51009768757/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7488014073/5000000000) (-3459616899/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1040830153/500000000) (-10006491771/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (766326449/5000000000) (543909333/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (178832379/625000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2722741283/5000000000) := isub (178832379/625000000) (2722741283/5000000000) (isub (1259238849/2500000000) (872266933/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5619291223/10000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (178832379/625000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (1/2) (65/128) (135/128) (15035/65536) (5619291223/10000000000) (178832379/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (135/128) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (135/128) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (766565/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (770459/1048576) := imul_nn (766565/1048576) (770459/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1501/2048) (1947/1048576) (by norm_num) hx2
  have hc2 : (7419870059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (297789129/400000000) := cos_encl2 _ (1501/2048) (isub (7419870059/10000000000) (297789129/400000000) (imul_nn (1486458547/2000000000) (7432305549/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-3105669/2500000000) (3105669/2500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (13040121/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1340830831/2000000000) := sin_encl2 _ (1501/2048) (iadd (13040121/19531250) (1340830831/2000000000) (imul_nn (3345171143/5000000000) (6690353821/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_px (-6900167/5000000000) (6900167/5000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1308113171/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2632109527/5000000000) := imul_nn (1308113171/2500000000) (2632109527/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2354130839/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4740553983/10000000000) := imul_nn (2354130839/5000000000) (4740553983/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3808113171/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7632109527/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2354130839/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4740553983/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3 : (607347/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (607347/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1189/1024) (1421/524288) (by norm_num) hx3
  have hc3 : (1979065847/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4007867823/10000000000) := cos_encl2 _ (1189/1024) (isub (1979065847/5000000000) (4007867823/10000000000) (imul_nn (3982992443/10000000000) (1991503537/5000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-24860749/10000000000) (24860749/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (286303749/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591672143/5000000000) := sin_encl2 _ (1189/1024) (iadd (286303749/312500000) (4591672143/5000000000) (imul_nn (9172515281/10000000000) (9172548973/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-10795313/10000000000) (10795313/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1137720899/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1156972121/5000000000) := imul_nn (1137720899/5000000000) (1156972121/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (263343443/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5302007843/10000000000) := imul_nn (263343443/500000000) (5302007843/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8753947241/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (549317603/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4987565269/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5021280913/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4 : (1533079/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1533079/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3001/2048) (3433/1048576) (by norm_num) hx4
  have hc4 : (204025117/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (271311673/2500000000) := cos_encl2 _ (3001/2048) (isub (204025117/2000000000) (271311673/2500000000) (imul_nn (1052683317/10000000000) (3289653/31250000) pt60.1 hd4.1 (by norm_num)) (imul_px (-8139433/2500000000) (8139433/2500000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9940938177/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9947884407/10000000000) := sin_encl2 _ (3001/2048) (iadd (9940938177/10000000000) (9947884407/10000000000) (imul_nn (9944384643/10000000000) (9944437941/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-1723233/5000000000) (1723233/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (126826999/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (135655869/2500000000) := imul_nn (126826999/2500000000) (135655869/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4943624101/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (497394339/1000000000) := imul_nn (4943624101/10000000000) (497394339/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (9007601239/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4530196693/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14918754639/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (117316447/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5 : (1779795/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1779795/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (871/512) (4013/1048576) (by norm_num) hx5
  have hc5 : (-1338011279/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-252421891/2000000000) := cos_encl2 _ (871/512) (isub (-1338011279/10000000000) (-252421891/2000000000) (imul_py (-162508141/1250000000) (-650027803/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_px (-37946151/10000000000) (37946151/10000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4955041657/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9920106873/10000000000) := sin_encl2 _ (871/512) (iadd (4955041657/5000000000) (9920106873/10000000000) (imul_nn (9915058787/10000000000) (49575657/50000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4975473/10000000000) (4975473/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-598377067/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-560894923/10000000000) := imul_px (-598377067/10000000000) (-560894923/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4404146881/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (69318881/156250000) := imul_nn (4404146881/10000000000) (69318881/156250000) hp5 hs5 (by norm_num)
  have hS5 : (17416825411/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17559891849/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (241536269/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (12158071/6250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6 : (990771/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995277/524288) := imul_nn (990771/524288) (995277/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3879/2048) (2253/524288) (by norm_num) hx6
  have hc6 : (-804303557/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-156784547/500000000) := cos_encl2 _ (3879/2048) (isub (-804303557/2500000000) (-156784547/500000000) (imul_py (-3176467249/10000000000) (-3176437919/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-40746979/10000000000) (40746979/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734176837/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1186967677/1250000000) := sin_encl2 _ (3879/2048) (iadd (4734176837/5000000000) (1186967677/1250000000) (imul_nn (9482003769/10000000000) (9482091321/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-2730019/2000000000) (2730019/2000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-16417783/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-317802867/2500000000) := imul_px (-16417783/125000000) (-317802867/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3838477709/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3876621473/10000000000) := imul_nn (3838477709/10000000000) (3876621473/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16103402771/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16288680381/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23161379229/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23329535073/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7 : (538005/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (540523/262144) := imul_nn (538005/262144) (540523/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4213/2048) (1259/262144) (by norm_num) hx7
  have hc7 : (-1179081723/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4631356101/10000000000) := cos_encl2 _ (4213/2048) (isub (-1179081723/2500000000) (-4631356101/10000000000) (imul_py (-4673868449/10000000000) (-292113409/625000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-42458443/10000000000) (42458443/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2204494969/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8862976249/10000000000) := sin_encl2 _ (4213/2048) (iadd (2204494969/2500000000) (8862976249/10000000000) (imul_nn (8840427083/10000000000) (4420264521/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-22447207/10000000000) (22447207/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-891302341/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-434307991/2500000000) := imul_px (-891302341/5000000000) (-434307991/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (826910961/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3349891413/10000000000) := imul_nn (826910961/2500000000) (3349891413/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14320798089/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14551448417/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26469023073/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13339713243/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8 : (2299695/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310353/1048576) := imul_nn (2299695/1048576) (2310353/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2251/1024) (5329/1048576) (by norm_num) hx8
  have hc8 : (-5911931589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1457393267/2500000000) := cos_encl2 _ (2251/1024) (isub (-5911931589/10000000000) (-1457393267/2500000000) (imul_py (-5870790237/10000000000) (-293535721/500000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-5142669/1250000000) (5142669/1250000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065355623/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8125132411/10000000000) := sin_encl2 _ (2251/1024) (iadd (8065355623/10000000000) (8125132411/10000000000) (imul_nn (1619038349/2000000000) (8095296289/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-14918061/5000000000) (14918061/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-130636519/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1022195371/5000000000) := imul_px (-130636519/625000000) (-1022195371/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1414232069/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (114906771/400000000) := imul_nn (1414232069/5000000000) (114906771/400000000) hp8 hs8 (by norm_num)
  have hS8 : (2446122757/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (500282307/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29297487211/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29552095761/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9 : (1214977/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1220607/524288) := imul_nn (1214977/524288) (1220607/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4757/2048) (2815/524288) (by norm_num) hx9
  have hc9 : (-3434955971/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3395692721/5000000000) := cos_encl2 _ (4757/2048) (isub (-3434955971/5000000000) (-3395692721/5000000000) (imul_py (-3415348961/5000000000) (-3415299731/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-1960701/500000000) (1960701/500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1816687623/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7340206349/10000000000) := sin_encl2 _ (4757/2048) (iadd (1816687623/2500000000) (7340206349/10000000000) (imul_nn (7303425783/10000000000) (3651765529/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_nx (-36675291/10000000000) (36675291/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-114498587/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2244447281/10000000000) := imul_px (-114498587/500000000) (-2244447281/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1200774019/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2446736617/10000000000) := imul_nn (1200774019/5000000000) (2446736617/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1988128409/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5131305197/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31699035249/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15999416189/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10 : (1273237/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1279083/524288) := imul_nn (1273237/524288) (1279083/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4985/2048) (2923/524288) (by norm_num) hx10
  have hc10 : (-7636057393/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3781734097/5000000000) := cos_encl2 _ (4985/2048) (isub (-7636057393/10000000000) (-3781734097/5000000000) (imul_py (-151996437/200000000) (-7599703737/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-36235543/10000000000) (36235543/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1291393531/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3270904709/5000000000) := sin_encl2 _ (4985/2048) (iadd (1291393531/2000000000) (3270904709/5000000000) (imul_nn (6499338031/10000000000) (3249719521/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-5296297/1250000000) (5296297/1250000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2414734493/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-474072281/2000000000) := imul_px (-2414734493/10000000000) (-474072281/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (252948557/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2068702739/10000000000) := imul_nn (252948557/1250000000) (2068702739/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (235184611/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7892248989/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6744524741/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34067535117/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11 : (331485/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (332963/131072) := imul_nn (331485/131072) (332963/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5191/2048) (739/131072) (by norm_num) hx11
  have hc11 : (-8246215571/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1636354323/2000000000) := cos_encl2 _ (5191/2048) (isub (-8246215571/10000000000) (-1636354323/2000000000) (imul_py (-1026757359/1250000000) (-4106964157/5000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-32156699/10000000000) (32156699/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1414259567/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5749752663/10000000000) := sin_encl2 _ (5191/2048) (iadd (1414259567/2500000000) (5749752663/10000000000) (imul_nn (5703350139/10000000000) (712930099/1250000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-46311871/10000000000) (46311871/10000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-49726571/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2443896927/10000000000) := imul_px (-49726571/200000000) (-2443896927/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (844879269/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (866808179/5000000000) := imul_nn (844879269/5000000000) (866808179/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2519789501/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2724176031/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35412382243/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1432046059/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12 : (1373887/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1380161/524288) := imul_nn (1373887/524288) (1380161/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5379/2048) (3137/524288) (by norm_num) hx12
  have hc12 : (-8731774397/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2168166279/2500000000) := cos_encl2 _ (5379/2048) (isub (-8731774397/10000000000) (-2168166279/2500000000) (imul_py (-2175574411/2500000000) (-8702141869/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-29476753/10000000000) (29476753/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1218575917/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2489264843/5000000000) := sin_encl2 _ (5379/2048) (iadd (1218575917/2500000000) (2489264843/5000000000) (imul_nn (615796573/1250000000) (492646077/1000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-13017229/2500000000) (13017229/2500000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1260323833/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-495879517/2000000000) := imul_px (-1260323833/5000000000) (-495879517/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (348374363/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (44911831/312500000) := imul_nn (348374363/2500000000) (44911831/312500000) hp12 hs12 (by norm_num)
  have hS12 : (314866417/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2968954477/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7361175939/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37238330067/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1484477239/10000000000) (-312406523/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (970467531/250000000) (7889871183/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3780971499/1250000000) (-1487638551/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7086452009/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8446958803/10000000000) := iadd (7086452009/10000000000) (8446958803/10000000000) (iadd (37334224001/10000000000) (38199729823/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2656685393/10000000000) (62904723/200000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9309582517/5000000000) (-18259166879/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1045123089/625000000) (134735493/78125000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (229356823/625000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (63030397/125000000) := isub (229356823/625000000) (63030397/125000000) (isub (1307240767/625000000) (680137537/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7086452009/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (229356823/625000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (1/2) (129/256) (339/320) (151349/524288) (7086452009/10000000000) (229356823/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (135/128) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (135/128) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2 : (766565/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (770459/1048576) := imul_nn (766565/1048576) (770459/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1501/2048) (1947/1048576) (by norm_num) hx2
  have hc2 : (7419870059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (297789129/400000000) := cos_encl2 _ (1501/2048) (isub (7419870059/10000000000) (297789129/400000000) (imul_nn (1486458547/2000000000) (7432305549/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-3105669/2500000000) (3105669/2500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (13040121/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1340830831/2000000000) := sin_encl2 _ (1501/2048) (iadd (13040121/19531250) (1340830831/2000000000) (imul_nn (3345171143/5000000000) (6690353821/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_px (-6900167/5000000000) (6900167/5000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2609152193/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (20999939/40000000) := imul_nn (2609152193/5000000000) (20999939/40000000) hp2 hc2 (by norm_num)
  have hi2 : (4695530767/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (945547131/2000000000) := imul_nn (4695530767/10000000000) (945547131/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7609152193/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (60999939/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4695530767/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (945547131/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3 : (607347/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (607347/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1189/1024) (1421/524288) (by norm_num) hx3
  have hc3 : (1979065847/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4007867823/10000000000) := cos_encl2 _ (1189/1024) (isub (1979065847/5000000000) (4007867823/10000000000) (imul_nn (3982992443/10000000000) (1991503537/5000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-24860749/10000000000) (24860749/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (286303749/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591672143/5000000000) := sin_encl2 _ (1189/1024) (iadd (286303749/312500000) (4591672143/5000000000) (imul_nn (9172515281/10000000000) (9172548973/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-10795313/10000000000) (10795313/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2265697941/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2304035187/10000000000) := imul_nn (2265697941/10000000000) (2304035187/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2622157583/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5279302937/10000000000) := imul_nn (2622157583/5000000000) (5279302937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17484002327/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17554019937/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9939845933/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (78179989/78125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4 : (1533079/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1533079/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3001/2048) (3433/1048576) (by norm_num) hx4
  have hc4 : (204025117/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (271311673/2500000000) := cos_encl2 _ (3001/2048) (isub (204025117/2000000000) (271311673/2500000000) (imul_nn (1052683317/10000000000) (3289653/31250000) pt60.1 hd4.1 (by norm_num)) (imul_px (-8139433/2500000000) (8139433/2500000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9940938177/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9947884407/10000000000) := sin_encl2 _ (3001/2048) (iadd (9940938177/10000000000) (9947884407/10000000000) (imul_nn (9944384643/10000000000) (9944437941/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-1723233/5000000000) (1723233/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (504568279/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (269846509/5000000000) := imul_nn (504568279/10000000000) (269846509/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4916926061/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (309192589/625000000) := imul_nn (4916926061/10000000000) (309192589/625000000) hp4 hs4 (by norm_num)
  have hS4 : (8994285303/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3618742591/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7428385997/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (934632501/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5 : (1779795/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1779795/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (871/512) (4013/1048576) (by norm_num) hx5
  have hc5 : (-1338011279/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-252421891/2000000000) := cos_encl2 _ (871/512) (isub (-1338011279/10000000000) (-252421891/2000000000) (imul_py (-162508141/1250000000) (-650027803/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_px (-37946151/10000000000) (37946151/10000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4955041657/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9920106873/10000000000) := sin_encl2 _ (871/512) (iadd (4955041657/5000000000) (9920106873/10000000000) (imul_nn (9915058787/10000000000) (49575657/50000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4975473/10000000000) (4975473/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-74328363/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-557379763/10000000000) := imul_px (-74328363/1250000000) (-557379763/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (87530917/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (881720883/2000000000) := imul_nn (87530917/200000000) (881720883/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (8696971851/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2192041649/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4808329461/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19362724431/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6 : (990771/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995277/524288) := imul_nn (990771/524288) (995277/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3879/2048) (2253/524288) (by norm_num) hx6
  have hc6 : (-804303557/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-156784547/500000000) := cos_encl2 _ (3879/2048) (isub (-804303557/2500000000) (-156784547/500000000) (imul_py (-3176467249/10000000000) (-3176437919/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-40746979/10000000000) (40746979/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734176837/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1186967677/1250000000) := sin_encl2 _ (3879/2048) (iadd (4734176837/5000000000) (1186967677/1250000000) (imul_nn (9482003769/10000000000) (9482091321/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-2730019/2000000000) (2730019/2000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-130426203/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1262345223/10000000000) := imul_px (-130426203/1000000000) (-1262345223/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3811705701/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3849583551/10000000000) := imul_nn (3811705701/10000000000) (3849583551/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2011210209/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16273987969/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4609004709/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11606153991/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7 : (538005/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (540523/262144) := imul_nn (538005/262144) (540523/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4213/2048) (1259/262144) (by norm_num) hx7
  have hc7 : (-1179081723/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4631356101/10000000000) := cos_encl2 _ (4213/2048) (isub (-1179081723/2500000000) (-4631356101/10000000000) (imul_py (-4673868449/10000000000) (-292113409/625000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-42458443/10000000000) (42458443/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2204494969/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8862976249/10000000000) := sin_encl2 _ (4213/2048) (iadd (2204494969/2500000000) (8862976249/10000000000) (imul_nn (8840427083/10000000000) (4420264521/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-22447207/10000000000) (22447207/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1769106103/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1724077061/10000000000) := imul_px (-1769106103/10000000000) (-1724077061/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (410324657/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1662262363/5000000000) := imul_nn (410324657/1250000000) (1662262363/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (14320575569/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3637477727/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26327620801/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6634208177/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8 : (2299695/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310353/1048576) := imul_nn (2299695/1048576) (2310353/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2251/1024) (5329/1048576) (by norm_num) hx8
  have hc8 : (-5911931589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1457393267/2500000000) := cos_encl2 _ (2251/1024) (isub (-5911931589/10000000000) (-1457393267/2500000000) (imul_py (-5870790237/10000000000) (-293535721/500000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-5142669/1250000000) (5142669/1250000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065355623/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8125132411/10000000000) := sin_encl2 _ (2251/1024) (iadd (8065355623/10000000000) (8125132411/10000000000) (imul_nn (1619038349/2000000000) (8095296289/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-14918061/5000000000) (14918061/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-414655013/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-405570307/2000000000) := imul_px (-414655013/2000000000) (-405570307/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (561116349/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (569885973/2000000000) := imul_nn (561116349/2000000000) (569885973/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1530912563/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12522059373/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14566601273/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29386262573/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9 : (1214977/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1220607/524288) := imul_nn (1214977/524288) (1220607/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4757/2048) (2815/524288) (by norm_num) hx9
  have hc9 : (-3434955971/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3395692721/5000000000) := cos_encl2 _ (4757/2048) (isub (-3434955971/5000000000) (-3395692721/5000000000) (imul_py (-3415348961/5000000000) (-3415299731/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-1960701/500000000) (1960701/500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1816687623/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7340206349/10000000000) := sin_encl2 _ (4757/2048) (iadd (1816687623/2500000000) (7340206349/10000000000) (imul_nn (7303425783/10000000000) (3651765529/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_nx (-36675291/10000000000) (36675291/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2270401117/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1112632961/5000000000) := imul_px (-2270401117/10000000000) (-1112632961/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1190512037/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (485165249/2000000000) := imul_nn (1190512037/5000000000) (485165249/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9976899387/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10296793451/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1575711331/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15906044409/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10 : (1273237/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1279083/524288) := imul_nn (1273237/524288) (1279083/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4985/2048) (2923/524288) (by norm_num) hx10
  have hc10 : (-7636057393/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3781734097/5000000000) := cos_encl2 _ (4985/2048) (isub (-7636057393/10000000000) (-3781734097/5000000000) (imul_py (-151996437/200000000) (-7599703737/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-36235543/10000000000) (36235543/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1291393531/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3270904709/5000000000) := sin_encl2 _ (4985/2048) (iadd (1291393531/2000000000) (3270904709/5000000000) (imul_nn (6499338031/10000000000) (3249719521/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-5296297/1250000000) (5296297/1250000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1196556427/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2349136451/10000000000) := imul_px (-1196556427/5000000000) (-2349136451/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (401093723/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (512544871/2500000000) := imul_nn (401093723/2000000000) (512544871/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (7583786533/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7947657/10000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6703939047/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16931134151/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11 : (331485/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (332963/131072) := imul_nn (331485/131072) (332963/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5191/2048) (739/131072) (by norm_num) hx11
  have hc11 : (-8246215571/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1636354323/2000000000) := cos_encl2 _ (5191/2048) (isub (-8246215571/10000000000) (-1636354323/2000000000) (imul_py (-1026757359/1250000000) (-4106964157/5000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-32156699/10000000000) (32156699/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1414259567/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5749752663/10000000000) := sin_encl2 _ (5191/2048) (iadd (1414259567/2500000000) (5749752663/10000000000) (imul_nn (5703350139/10000000000) (712930099/1250000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-46311871/10000000000) (46311871/10000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2463148809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-484222387/2000000000) := imul_px (-2463148809/10000000000) (-484222387/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (334800909/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (858727031/5000000000) := imul_nn (334800909/2000000000) (858727031/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1280159431/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1105309013/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1759684989/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8894930591/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1370842233/5000000000) (-2520313879/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (9279588809/2500000000) (1884613419/500000000) hT hI11 (by norm_num)
  have e3 := icmul (-27094636899/10000000000) (-5326446257/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7282033871/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (533732701/625000000) := iadd (7282033871/10000000000) (533732701/625000000) (iadd (3437667077/1000000000) (35171954501/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5400672599/10000000000) (5854683679/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-4412719473/2500000000) (-1732189911/1000000000) hM hI11 (by norm_num)
  have f3 := icmul (3682809999/2000000000) (9445997341/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3830577027/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (636438947/1250000000) := isub (3830577027/10000000000) (636438947/1250000000) (isub (22722571709/10000000000) (23505561571/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7282033871/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3830577027/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (129/256) (65/128) (339/320) (5011363/16777216) (7282033871/10000000000) (3830577027/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (21/20) ≤ t) (h4 : t ≤ (135/128)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (135/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (383349/524288) := imul_nn (381579/524288) (383349/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (747/1024) (885/524288) (by norm_num) hx2
  have hc2 : (1860967123/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1493275981/2000000000) := cos_encl2 _ (747/1024) (isub (1860967123/2500000000) (1493275981/2000000000) (imul_nn (7455118887/10000000000) (745512951/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2250079/2000000000) (2250079/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6652317619/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (834686961/1250000000) := sin_encl2 _ (747/1024) (iadd (6652317619/10000000000) (834686961/1250000000) (imul_nn (1332980381/2000000000) (3332455701/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6292143/5000000000) (6292143/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (650863679/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5251016421/10000000000) := imul_nn (650863679/1250000000) (5251016421/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (232661387/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4696203509/10000000000) := imul_nn (232661387/500000000) (4696203509/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1900863679/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15251016421/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (232661387/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4696203509/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1215255/1048576) := imul_nn (1209577/1048576) (1215255/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (37/32) (2839/1048576) (by norm_num) hx3
  have hc3 : (2001475467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2026264403/5000000000) := cos_encl2 _ (37/32) (isub (2001475467/5000000000) (2026264403/5000000000) (imul_nn (503466561/1250000000) (1006936813/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12390777/5000000000) (12390777/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285513207/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9163896479/10000000000) := sin_encl2 _ (37/32) (iadd (2285513207/2500000000) (9163896479/10000000000) (imul_nn (9152957879/10000000000) (2288247857/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10905051/10000000000) (10905051/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2271770789/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (36245837/156250000) := imul_nn (2271770789/10000000000) (36245837/156250000) hp3 hc3 (by norm_num)
  have hi3 : (2594167267/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5245563767/10000000000) := imul_nn (2594167267/5000000000) (5245563767/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17478680221/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17570749989/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4920781137/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2485441819/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4 : (381579/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (383349/262144) := imul_nn (381579/262144) (383349/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (747/512) (885/262144) (by norm_num) hx4
  have hc4 : (16909931/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (57467023/500000000) := cos_encl2 _ (747/512) (isub (16909931/156250000) (57467023/500000000) (imul_nn (557892421/5000000000) (557895601/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16774629/5000000000) (16774629/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933731983/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4970661227/5000000000) := sin_encl2 _ (747/512) (iadd (9933731983/10000000000) (4970661227/5000000000) (imul_nn (4968749451/5000000000) (1987511107/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3766919/10000000000) (3766919/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (132380649/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (284240047/5000000000) := imul_nn (132380649/2500000000) (284240047/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4860434857/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4917119093/10000000000) := imul_nn (4860434857/10000000000) (4917119093/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18008202817/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18139230083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14701997131/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14858886369/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5 : (885999/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (890129/524288) := imul_nn (885999/524288) (890129/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3469/2048) (2065/524288) (by norm_num) hx5
  have hc5 : (-316624813/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-594155929/5000000000) := cos_encl2 _ (3469/2048) (isub (-316624813/2500000000) (-594155929/5000000000) (imul_py (-306852579/2500000000) (-613700397/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4886117/1250000000) (4886117/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9919475981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1241152713/1250000000) := sin_encl2 _ (3469/2048) (iadd (9919475981/10000000000) (1241152713/1250000000) (imul_nn (620269397/625000000) (9924387333/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4834371/10000000000) (4834371/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-139829697/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-518231591/10000000000) := imul_px (-139829697/2500000000) (-518231591/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (86519137/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1096250203/2500000000) := imul_nn (86519137/200000000) (1096250203/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (17448884029/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4405249623/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19027953981/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19243887181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6 : (1972735/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1981953/1048576) := imul_nn (1972735/1048576) (1981953/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1931/1024) (4609/1048576) (by norm_num) hx6
  have hc6 : (-3139442803/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-152791359/500000000) := cos_encl2 _ (1931/1024) (isub (-3139442803/10000000000) (-152791359/500000000) (imul_py (-1548824977/5000000000) (-3097620029/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-41792849/10000000000) (41792849/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9494423983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4760873591/5000000000) := sin_encl2 _ (1931/1024) (iadd (9494423983/10000000000) (4760873591/5000000000) (imul_nn (9508039657/10000000000) (2377032877/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6807837/5000000000) (6807837/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1263856559/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1213093857/10000000000) := imul_px (-1263856559/10000000000) (-1213093857/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3769070283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (479150417/1250000000) := imul_nn (3769070283/10000000000) (479150417/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1618502747/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3281580927/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2849628033/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23077090517/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7 : (267807/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (269025/131072) := imul_nn (267807/131072) (269025/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2097/1024) (609/131072) (by norm_num) hx7
  have hc7 : (-2316463661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2275163419/5000000000) := cos_encl2 _ (2097/1024) (isub (-2316463661/5000000000) (-2275163419/5000000000) (imul_py (-2295825931/5000000000) (-2295801149/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2063773/500000000) (2063773/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8862078969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1113105407/1250000000) := sin_encl2 _ (2097/1024) (iadd (8862078969/10000000000) (1113105407/1250000000) (imul_nn (8883413167/10000000000) (4441754529/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10667099/5000000000) (10667099/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-431165837/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1668356113/10000000000) := imul_px (-431165837/2500000000) (-1668356113/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1624619961/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3314935831/10000000000) := imul_nn (1624619961/5000000000) (3314935831/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7230182061/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7369774261/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13023132093/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6598006587/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2300093/1048576) := imul_nn (2289475/1048576) (2300093/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2241/1024) (5309/1048576) (by norm_num) hx8
  have hc8 : (-5832731189/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5750106433/10000000000) := cos_encl2 _ (2241/1024) (isub (-5832731189/10000000000) (-5750106433/10000000000) (imul_py (-5791455927/10000000000) (-1158276339/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20637631/5000000000) (20637631/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (406140717/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (327262551/400000000) := sin_encl2 _ (2241/1024) (iadd (406140717/500000000) (327262551/400000000) (imul_nn (2038034203/2500000000) (8152241303/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3665309/1250000000) (3665309/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-405790369/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-61499269/312500000) := imul_px (-405790369/2000000000) (-61499269/312500000) hp8 hc8 (by norm_num)
  have hi8 : (556007399/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1423003939/5000000000) := imul_nn (556007399/2000000000) (1423003939/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (12431412277/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6385785957/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28826301181/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14619017113/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9 : (2418685/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2429955/1048576) := imul_nn (2418685/1048576) (2429955/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4735/2048) (5635/1048576) (by norm_num) hx9
  have hc9 : (-6791490319/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6712111029/10000000000) := cos_encl2 _ (4735/2048) (isub (-6791490319/10000000000) (-6712111029/10000000000) (imul_py (-3375924711/5000000000) (-3375875963/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-39640897/10000000000) (39640897/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1468018849/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7412769029/10000000000) := sin_encl2 _ (4735/2048) (iadd (1468018849/2000000000) (7412769029/10000000000) (imul_nn (7376378379/10000000000) (1475296979/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-18142067/5000000000) (18142067/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2225302311/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-135116277/625000000) := imul_px (-2225302311/10000000000) (-135116277/625000000) hp9 hc9 (by norm_num)
  have hi9 : (472824697/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2428870731/10000000000) := imul_nn (472824697/2000000000) (2428870731/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5103054983/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5304855741/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15595212333/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31666904957/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10 : (2535157/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2546955/1048576) := imul_nn (2535157/1048576) (2546955/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4963/2048) (5899/1048576) (by norm_num) hx10
  have hc10 : (-7566587729/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7492426149/10000000000) := cos_encl2 _ (4963/2048) (isub (-7566587729/10000000000) (-7492426149/10000000000) (imul_py (-1505913303/2000000000) (-7529447363/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18510607/5000000000) (18510607/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (326911889/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6623060457/10000000000) := sin_encl2 _ (4963/2048) (iadd (326911889/500000000) (6623060457/10000000000) (imul_nn (131611941/200000000) (6580701187/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-4235927/1000000000) (4235927/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2350107603/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1142792181/5000000000) := imul_px (-2350107603/10000000000) (-1142792181/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1994506683/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (128566083/625000000) := imul_nn (1994506683/10000000000) (128566083/625000000) hp10 hs10 (by norm_num)
  have hS10 : (7856002363/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (104051589/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33184931349/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6744792457/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11 : (1320047/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1325969/524288) := imul_nn (1320047/524288) (1325969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (323/128) (2961/524288) (by norm_num) hx11
  have hc11 : (-8182219949/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1623325983/2000000000) := cos_encl2 _ (323/128) (isub (-8182219949/10000000000) (-1623325983/2000000000) (imul_py (-8149489917/10000000000) (-8149359947/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2045627/625000000) (2045627/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (114984179/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2920676231/5000000000) := sin_encl2 _ (323/128) (iadd (114984179/200000000) (2920676231/5000000000) (imul_nn (5795234493/10000000000) (5795326919/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46025543/10000000000) (46025543/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-605311761/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-471451937/2000000000) := imul_px (-605311761/2500000000) (-471451937/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (834852557/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1728547689/10000000000) := imul_nn (834852557/5000000000) (1728547689/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (5434755319/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1193373487/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34854636463/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17726254987/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12 : (683853/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (687027/262144) := imul_nn (683853/262144) (687027/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5355/2048) (1587/262144) (by norm_num) hx12
  have hc12 : (-8674409211/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8613371329/10000000000) := cos_encl2 _ (5355/2048) (isub (-8674409211/10000000000) (-8613371329/10000000000) (imul_py (-8643969471/10000000000) (-8643811069/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1521987/500000000) (1521987/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (621959767/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5080430157/10000000000) := sin_encl2 _ (5355/2048) (iadd (621959767/1250000000) (5080430157/10000000000) (imul_nn (1257002019/2500000000) (5028100217/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2616497/500000000) (2616497/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-491188703/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2391773611/10000000000) := imul_px (-491188703/2000000000) (-2391773611/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (690826809/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (359599403/2500000000) := imul_nn (690826809/5000000000) (359599403/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (744702951/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (55860841/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36236290081/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18445453793/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-439904123/2500000000) (-1442861967/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (7609620917/2000000000) (7781675819/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1473566109/500000000) (-7175320833/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6817165913/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2191058449/2500000000) := iadd (6817165913/10000000000) (2191058449/2500000000) (iadd (36288488093/10000000000) (4683189641/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1563876197/5000000000) (235662923/625000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9078621789/5000000000) (-17551953007/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2072480427/1250000000) (1078798209/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3418934057/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (534800693/1000000000) := isub (3418934057/10000000000) (534800693/1000000000) (isub (20679705401/10000000000) (10963925173/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6817165913/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3418934057/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (65/128) (33/64) (135/128) (1187513/4194304) (6817165913/10000000000) (3418934057/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (135/128) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (135/128) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2 : (766565/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (770459/1048576) := imul_nn (766565/1048576) (770459/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1501/2048) (1947/1048576) (by norm_num) hx2
  have hc2 : (7419870059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (297789129/400000000) := cos_encl2 _ (1501/2048) (isub (7419870059/10000000000) (297789129/400000000) (imul_nn (1486458547/2000000000) (7432305549/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-3105669/2500000000) (3105669/2500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (13040121/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1340830831/2000000000) := sin_encl2 _ (1501/2048) (iadd (13040121/19531250) (1340830831/2000000000) (imul_nn (3345171143/5000000000) (6690353821/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_px (-6900167/5000000000) (6900167/5000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (207604911/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5235789051/10000000000) := imul_nn (207604911/400000000) (5235789051/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4670172411/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1178738023/2500000000) := imul_nn (4670172411/10000000000) (1178738023/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (607604911/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15235789051/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4670172411/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1178738023/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3 : (607347/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (607347/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1189/1024) (1421/524288) (by norm_num) hx3
  have hc3 : (1979065847/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4007867823/10000000000) := cos_encl2 _ (1189/1024) (isub (1979065847/5000000000) (4007867823/10000000000) (imul_nn (3982992443/10000000000) (1991503537/5000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-24860749/10000000000) (24860749/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (286303749/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591672143/5000000000) := sin_encl2 _ (1189/1024) (iadd (286303749/312500000) (4591672143/5000000000) (imul_nn (9172515281/10000000000) (9172548973/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_px (-10795313/10000000000) (10795313/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1123167397/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2294168893/10000000000) := imul_nn (1123167397/5000000000) (2294168893/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1299874027/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5256696009/10000000000) := imul_nn (1299874027/2500000000) (5256696009/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17436457569/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2191244743/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9869668519/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9971648101/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4 : (1533079/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1533079/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3001/2048) (3433/1048576) (by norm_num) hx4
  have hc4 : (204025117/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (271311673/2500000000) := cos_encl2 _ (3001/2048) (isub (204025117/2000000000) (271311673/2500000000) (imul_nn (1052683317/10000000000) (3289653/31250000) pt60.1 hd4.1 (by norm_num)) (imul_px (-8139433/2500000000) (8139433/2500000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9940938177/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9947884407/10000000000) := sin_encl2 _ (3001/2048) (iadd (9940938177/10000000000) (9947884407/10000000000) (imul_nn (9944384643/10000000000) (9944437941/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-1723233/5000000000) (1723233/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (9982661/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (536778407/10000000000) := imul_nn (9982661/200000000) (536778407/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2431980373/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (615045591/1250000000) := imul_nn (2431980373/5000000000) (615045591/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (17935590619/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18066736351/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2946725853/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14892012829/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5 : (1779795/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1779795/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (871/512) (4013/1048576) (by norm_num) hx5
  have hc5 : (-1338011279/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-252421891/2000000000) := cos_encl2 _ (871/512) (isub (-1338011279/10000000000) (-252421891/2000000000) (imul_py (-162508141/1250000000) (-650027803/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_px (-37946151/10000000000) (37946151/10000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4955041657/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9920106873/10000000000) := sin_encl2 _ (871/512) (iadd (4955041657/5000000000) (9920106873/10000000000) (imul_nn (9915058787/10000000000) (49575657/50000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4975473/10000000000) (4975473/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-590900347/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-550415269/10000000000) := imul_px (-590900347/10000000000) (-550415269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2160930319/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4380975467/10000000000) := imul_nn (2160930319/5000000000) (4380975467/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (542021571/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8758160541/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19055489903/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2409123537/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6 : (990771/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995277/524288) := imul_nn (990771/524288) (995277/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3879/2048) (2253/524288) (by norm_num) hx6
  have hc6 : (-804303557/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-156784547/500000000) := cos_encl2 _ (3879/2048) (isub (-804303557/2500000000) (-156784547/500000000) (imul_py (-3176467249/10000000000) (-3176437919/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_px (-40746979/10000000000) (40746979/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734176837/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1186967677/1250000000) := sin_encl2 _ (3879/2048) (iadd (4734176837/5000000000) (1186967677/1250000000) (imul_nn (9482003769/10000000000) (9482091321/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-2730019/2000000000) (2730019/2000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-323791319/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1244797953/10000000000) := imul_px (-323791319/2500000000) (-1244797953/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3758720963/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3822734103/10000000000) := imul_nn (3758720963/10000000000) (3822734103/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4012381249/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16271523129/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11407105433/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23095722399/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7 : (538005/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (540523/262144) := imul_nn (538005/262144) (540523/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4213/2048) (1259/262144) (by norm_num) hx7
  have hc7 : (-1179081723/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4631356101/10000000000) := cos_encl2 _ (4213/2048) (isub (-1179081723/2500000000) (-4631356101/10000000000) (imul_py (-4673868449/10000000000) (-292113409/625000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-42458443/10000000000) (42458443/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2204494969/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8862976249/10000000000) := sin_encl2 _ (4213/2048) (iadd (2204494969/2500000000) (8862976249/10000000000) (imul_nn (8840427083/10000000000) (4420264521/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-22447207/10000000000) (22447207/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1755709849/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-849032557/5000000000) := imul_px (-1755709849/10000000000) (-849032557/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (646614239/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3299350331/10000000000) := imul_nn (646614239/2000000000) (3299350331/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14293815147/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2914691603/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26047282061/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2639507273/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8 : (2299695/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310353/1048576) := imul_nn (2299695/1048576) (2310353/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2251/1024) (5329/1048576) (by norm_num) hx8
  have hc8 : (-5911931589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1457393267/2500000000) := cos_encl2 _ (2251/1024) (isub (-5911931589/10000000000) (-1457393267/2500000000) (imul_py (-5870790237/10000000000) (-293535721/500000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-5142669/1250000000) (5142669/1250000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065355623/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8125132411/10000000000) := sin_encl2 _ (2251/1024) (iadd (8065355623/10000000000) (8125132411/10000000000) (imul_nn (1619038349/2000000000) (8095296289/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-14918061/5000000000) (14918061/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2056502197/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1995174101/10000000000) := imul_px (-2056502197/10000000000) (-1995174101/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2760371723/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2826377877/10000000000) := imul_nn (2760371723/10000000000) (2826377877/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (244746259/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6289141957/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3600956723/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29221450607/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9 : (1214977/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1220607/524288) := imul_nn (1214977/524288) (1220607/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4757/2048) (2815/524288) (by norm_num) hx9
  have hc9 : (-3434955971/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3395692721/5000000000) := cos_encl2 _ (4757/2048) (isub (-3434955971/5000000000) (-3395692721/5000000000) (imul_py (-3415348961/5000000000) (-3415299731/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-1960701/500000000) (1960701/500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1816687623/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7340206349/10000000000) := sin_encl2 _ (4757/2048) (iadd (1816687623/2500000000) (7340206349/10000000000) (imul_nn (7303425783/10000000000) (3651765529/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_nx (-36675291/10000000000) (36675291/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-225099797/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-437478683/2000000000) := imul_px (-225099797/1000000000) (-437478683/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (234050067/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (481018963/2000000000) := imul_nn (234050067/1000000000) (481018963/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (499315749/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10390890499/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15574077227/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15813272711/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10 : (1273237/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1279083/524288) := imul_nn (1273237/524288) (1279083/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4985/2048) (2923/524288) (by norm_num) hx10
  have hc10 : (-7636057393/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3781734097/5000000000) := cos_encl2 _ (4985/2048) (isub (-7636057393/10000000000) (-3781734097/5000000000) (imul_py (-151996437/200000000) (-7599703737/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-36235543/10000000000) (36235543/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1291393531/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3270904709/5000000000) := sin_encl2 _ (4985/2048) (iadd (1291393531/2000000000) (3270904709/5000000000) (imul_nn (6499338031/10000000000) (3249719521/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-5296297/1250000000) (5296297/1250000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-592921049/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-92290237/400000000) := imul_px (-592921049/2500000000) (-92290237/400000000) hp10 hc10 (by norm_num)
  have hi10 : (246214377/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (507955389/2500000000) := imul_nn (246214377/1250000000) (507955389/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (59489303/78125000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4041817287/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3311786947/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16829183489/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11 : (331485/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (332963/131072) := imul_nn (331485/131072) (332963/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5191/2048) (739/131072) (by norm_num) hx11
  have hc11 : (-8246215571/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1636354323/2000000000) := cos_encl2 _ (5191/2048) (isub (-8246215571/10000000000) (-1636354323/2000000000) (imul_py (-1026757359/1250000000) (-4106964157/5000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-32156699/10000000000) (32156699/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1414259567/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5749752663/10000000000) := sin_encl2 _ (5191/2048) (iadd (1414259567/2500000000) (5749752663/10000000000) (imul_nn (5703350139/10000000000) (712930099/1250000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-46311871/10000000000) (46311871/10000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-48803687/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1188089181/5000000000) := imul_px (-48803687/200000000) (-1188089181/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (821468293/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1701441873/10000000000) := imul_nn (821468293/5000000000) (1701441873/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2587223217/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1426864053/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4345100757/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35359808851/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12 : (1373887/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1380161/524288) := imul_nn (1373887/524288) (1380161/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5379/2048) (3137/524288) (by norm_num) hx12
  have hc12 : (-8731774397/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2168166279/2500000000) := cos_encl2 _ (5379/2048) (isub (-8731774397/10000000000) (-2168166279/2500000000) (imul_py (-2175574411/2500000000) (-8702141869/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-29476753/10000000000) (29476753/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1218575917/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2489264843/5000000000) := sin_encl2 _ (5379/2048) (iadd (1218575917/2500000000) (2489264843/5000000000) (imul_nn (615796573/1250000000) (492646077/1000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-13017229/2500000000) (13017229/2500000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1236092521/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2408238397/10000000000) := imul_px (-1236092521/5000000000) (-2408238397/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1353503807/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (56381881/400000000) := imul_nn (1353503807/10000000000) (56381881/400000000) hp12 hs12 (by norm_num)
  have hS12 : (168891337/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (659843563/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36114309863/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9192338969/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp130 rp131 h1 h2
  have hx13 : (709157/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (712411/262144) := imul_nn (709157/262144) (712411/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5553/2048) (1627/262144) (by norm_num) hx13
  have hc13 : (-4557422141/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9062904117/10000000000) := cos_encl2 _ (5553/2048) (isub (-4557422141/5000000000) (-9062904117/10000000000) (imul_py (-9088961729/10000000000) (-908878667/1000000000) pt129.1 hd13.1 (by norm_num)) (imul_px (-25882553/10000000000) (25882553/10000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2056866851/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2113317767/5000000000) := sin_encl2 _ (5553/2048) (iadd (2056866851/5000000000) (2113317767/5000000000) (imul_nn (4170144457/10000000000) (4170224779/10000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-11282151/2000000000) (11282151/2000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-154865673/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-482969917/2000000000) := imul_px (-154865673/625000000) (-482969917/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (1096121949/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (574500879/5000000000) := imul_nn (1096121949/10000000000) (574500879/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (219151/9765625) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (88436823/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9302607953/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18959178817/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-435274989/10000000000) (-6793681/625000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39245377301/10000000000) (40169760119/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-2013253749/625000000) (-6278608921/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (824755291/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4334008309/5000000000) := iadd (824755291/1250000000) (4334008309/5000000000) (iadd (4851262789/1250000000) (40061061223/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5917077/250000000) (468438797/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1166433853/625000000) (-4505950727/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (14249585337/10000000000) (7468511427/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1661731567/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1070046781/2000000000) := isub (1661731567/5000000000) (1070046781/2000000000) (isub (4565121497/2500000000) (9799909621/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (824755291/1250000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1661731567/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (33/64) (339/320) (2280425/8388608) (824755291/1250000000) (1661731567/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (135/128) with g2 | g2
    · 
      exact bx0 σ t h1 g1 h3 g2
    · 
      rcases le_total σ (129/256) with g3 | g3
      · 
        exact bx1 σ t h1 g3 g2 h4
      · 
        exact bx2 σ t g3 g1 g2 h4
  · 
    rcases le_total t (135/128) with g4 | g4
    · 
      exact bx3 σ t g1 h2 h3 g4
    · 
      exact bx4 σ t g1 h2 g4 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (21/20) ≤ |s.im| → |s.im| ≤ (339/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c38
end EM

#print axioms EM.RB_T120_c38.zeta_ne_zero_rect
