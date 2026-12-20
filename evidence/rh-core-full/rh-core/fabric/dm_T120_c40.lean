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

namespace RB_T120_c40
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

theorem pt0 : ((7445358461/10000000000) ≤ Real.cos (1497/2048) ∧ Real.cos (1497/2048) ≤ (3722679231/5000000000)) ∧ ((3337912423/5000000000) ≤ Real.sin (1497/2048) ∧ Real.sin (1497/2048) ≤ (6675824847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4005389099/10000000000) ≤ Real.cos (2373/2048) ∧ Real.cos (2373/2048) ≤ (40053891/100000000)) ∧ ((9162797507/10000000000) ≤ Real.sin (2373/2048) ∧ Real.sin (2373/2048) ≤ (2290699377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((543336261/5000000000) ≤ Real.cos (1497/1024) ∧ Real.cos (1497/1024) ≤ (1086672523/10000000000)) ∧ ((9940781801/10000000000) ≤ Real.sin (1497/1024) ∧ Real.sin (1497/1024) ≤ (4970390901/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-630662163/5000000000) ≤ Real.cos (869/512) ∧ Real.cos (869/512) ≤ (-50452973/400000000)) ∧ ((9920134119/10000000000) ≤ Real.sin (869/512) ∧ Real.sin (869/512) ≤ (248003353/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1166238519/2000000000) ≤ Real.cos (1123/512) ∧ Real.cos (1123/512) ≤ (-2915596297/5000000000)) ∧ ((4061932819/5000000000) ≤ Real.sin (1123/512) ∧ Real.sin (1123/512) ≤ (8123865639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6791371633/10000000000) ≤ Real.cos (2373/1024) ∧ Real.cos (2373/1024) ≤ (-424460727/625000000)) ∧ ((7340113851/10000000000) ≤ Real.sin (2373/1024) ∧ Real.sin (2373/1024) ≤ (1835028463/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7564803299/10000000000) ≤ Real.cos (2487/1024) ∧ Real.cos (2487/1024) ≤ (-3782401649/5000000000)) ∧ ((6540164451/10000000000) ≤ Real.sin (2487/1024) ∧ Real.sin (2487/1024) ≤ (1635041113/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8180499461/10000000000) ≤ Real.cos (5179/2048) ∧ Real.cos (5179/2048) ≤ (-409024973/500000000)) ∧ ((5751471861/10000000000) ≤ Real.sin (5179/2048) ∧ Real.sin (5179/2048) ≤ (2875735931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2168320611/2500000000) ≤ Real.cos (5367/2048) ∧ Real.cos (5367/2048) ≤ (-8673282443/10000000000)) ∧ ((995473187/2000000000) ≤ Real.sin (5367/2048) ∧ Real.sin (5367/2048) ≤ (311085371/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2265576911/2500000000) ≤ Real.cos (1385/512) ∧ Real.cos (1385/512) ≤ (-9062307643/10000000000)) ∧ ((4227833981/10000000000) ≤ Real.sin (1385/512) ∧ Real.sin (1385/512) ≤ (2113916991/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9594827489/10000000000) ≤ Real.cos (5849/2048) ∧ Real.cos (5849/2048) ≤ (-299838359/312500000)) ∧ ((352209221/1250000000) ≤ Real.sin (5849/2048) ∧ Real.sin (5849/2048) ≤ (2817673769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4882441161/5000000000) ≤ Real.cos (5989/2048) ∧ Real.cos (5989/2048) ≤ (-9764882321/10000000000)) ∧ ((431141427/2000000000) ≤ Real.sin (5989/2048) ∧ Real.sin (5989/2048) ≤ (8420731/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4941354039/5000000000) ≤ Real.cos (765/256) ∧ Real.cos (765/256) ≤ (-9882708077/10000000000)) ∧ ((190889409/1250000000) ≤ Real.sin (765/256) ∧ Real.sin (765/256) ≤ (1527115273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2489137767/2500000000) ≤ Real.cos (6243/2048) ∧ Real.cos (6243/2048) ≤ (-9956551067/10000000000)) ∧ ((116397141/1250000000) ≤ Real.sin (6243/2048) ∧ Real.sin (6243/2048) ≤ (931177129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2498369007/2500000000) ≤ Real.cos (795/256) ∧ Real.cos (795/256) ≤ (-9993476027/10000000000)) ∧ ((14446419/400000000) ≤ Real.sin (795/256) ∧ Real.sin (795/256) ≤ (90290119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((3706336517/5000000000) ≤ Real.cos (1507/2048) ∧ Real.cos (1507/2048) ≤ (1482534607/2000000000)) ∧ ((6712099409/10000000000) ≤ Real.sin (1507/2048) ∧ Real.sin (1507/2048) ≤ (671209941/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((1966841619/5000000000) ≤ Real.cos (2389/2048) ∧ Real.cos (2389/2048) ≤ (3933683239/10000000000)) ∧ ((4596904833/5000000000) ≤ Real.sin (2389/2048) ∧ Real.sin (2389/2048) ≤ (9193809667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((494772151/5000000000) ≤ Real.cos (1507/1024) ∧ Real.cos (1507/1024) ≤ (989544303/10000000000)) ∧ ((9950919659/10000000000) ≤ Real.sin (1507/1024) ∧ Real.sin (1507/1024) ≤ (497545983/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-137748663/1000000000) ≤ Real.cos (875/512) ∧ Real.cos (875/512) ≤ (-1377486629/10000000000)) ∧ ((9904672159/10000000000) ≤ Real.sin (875/512) ∧ Real.sin (875/512) ≤ (61904201/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-1627532839/5000000000) ≤ Real.cos (487/256) ∧ Real.cos (487/256) ≤ (-3255065677/10000000000)) ∧ ((9455397793/10000000000) ≤ Real.sin (487/256) ∧ Real.sin (487/256) ≤ (4727698897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-4751386889/10000000000) ≤ Real.cos (4231/2048) ∧ Real.cos (4231/2048) ≤ (-593923361/1250000000)) ∧ ((1759821839/2000000000) ≤ Real.sin (4231/2048) ∧ Real.sin (4231/2048) ≤ (2199777299/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-594956467/1000000000) ≤ Real.cos (2261/1024) ∧ Real.cos (2261/1024) ≤ (-5949564669/10000000000)) ∧ ((2009394813/2500000000) ≤ Real.sin (2261/1024) ∧ Real.sin (2261/1024) ≤ (8037579253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-6905227237/10000000000) ≤ Real.cos (2389/1024) ∧ Real.cos (2389/1024) ≤ (-1726306809/2500000000)) ∧ ((1446621399/2000000000) ≤ Real.sin (2389/1024) ∧ Real.sin (2389/1024) ≤ (1808276749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-1533840043/2000000000) ≤ Real.cos (5007/2048) ∧ Real.cos (5007/2048) ≤ (-3834600107/5000000000)) ∧ ((6417426903/10000000000) ≤ Real.sin (5007/2048) ∧ Real.sin (5007/2048) ≤ (802178363/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2069397963/2500000000) ≤ Real.cos (2607/1024) ∧ Real.cos (2607/1024) ≤ (-8277591851/10000000000)) ∧ ((2805417667/5000000000) ≤ Real.sin (2607/1024) ∧ Real.sin (2607/1024) ≤ (1122167067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((7389688033/10000000000) ≤ Real.cos (757/1024) ∧ Real.cos (757/1024) ≤ (3694844017/5000000000)) ∧ ((3368698219/5000000000) ≤ Real.sin (757/1024) ∧ Real.sin (757/1024) ≤ (6737396439/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((1944372437/5000000000) ≤ Real.cos (2399/2048) ∧ Real.cos (2399/2048) ≤ (31109959/80000000)) ∧ ((9212907429/10000000000) ≤ Real.sin (2399/2048) ∧ Real.sin (2399/2048) ≤ (921290743/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((460748923/5000000000) ≤ Real.cos (757/512) ∧ Real.cos (757/512) ≤ (921497847/10000000000)) ∧ ((9957451567/10000000000) ≤ Real.sin (757/512) ∧ Real.sin (757/512) ≤ (622340723/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-72499651/500000000) ≤ Real.cos (3515/2048) ∧ Real.cos (3515/2048) ≤ (-1449993019/10000000000)) ∧ ((9894317573/10000000000) ≤ Real.sin (3515/2048) ∧ Real.sin (3515/2048) ≤ (4947158787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-208339989/625000000) ≤ Real.cos (3913/2048) ∧ Real.cos (3913/2048) ≤ (-3333439823/10000000000)) ∧ ((1885610553/2000000000) ≤ Real.sin (3913/2048) ∧ Real.sin (3913/2048) ≤ (4714026383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-4832813607/10000000000) ≤ Real.cos (2125/1024) ∧ Real.cos (2125/1024) ≤ (-2416406803/5000000000)) ∧ ((1750930183/2000000000) ≤ Real.sin (2125/1024) ∧ Real.sin (2125/1024) ≤ (2188662729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-94183933/156250000) ≤ Real.cos (2271/1024) ∧ Real.cos (2271/1024) ≤ (-6027771711/10000000000)) ∧ ((79790957/100000000) ≤ Real.sin (2271/1024) ∧ Real.sin (2271/1024) ≤ (7979095701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-279161221/400000000) ≤ Real.cos (4799/2048) ∧ Real.cos (4799/2048) ≤ (-1744757631/2500000000)) ∧ ((7161922433/10000000000) ≤ Real.sin (4799/2048) ∧ Real.sin (4799/2048) ≤ (3580961217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1547538721/2000000000) ≤ Real.cos (5029/2048) ∧ Real.cos (5029/2048) ≤ (-1934423401/2500000000)) ∧ ((6334674237/10000000000) ≤ Real.sin (5029/2048) ∧ Real.sin (5029/2048) ≤ (3167337119/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-2085020211/2500000000) ≤ Real.cos (5237/2048) ∧ Real.cos (5237/2048) ≤ (-8340080843/10000000000)) ∧ ((2758761113/5000000000) ≤ Real.sin (5237/2048) ∧ Real.sin (5237/2048) ≤ (5517522227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((3699774667/5000000000) ≤ Real.cos (1511/2048) ∧ Real.cos (1511/2048) ≤ (1479909867/2000000000)) ∧ ((269062579/400000000) ≤ Real.sin (1511/2048) ∧ Real.sin (1511/2048) ≤ (1681641119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((244451607/625000000) ≤ Real.cos (1197/1024) ∧ Real.cos (1197/1024) ≤ (3911225713/10000000000)) ∧ ((1150423247/1250000000) ≤ Real.sin (1197/1024) ∧ Real.sin (1197/1024) ≤ (9203385977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((191105331/2000000000) ≤ Real.cos (3021/2048) ∧ Real.cos (3021/2048) ≤ (1866263/19531250)) ∧ ((4977121879/5000000000) ≤ Real.sin (3021/2048) ∧ Real.sin (3021/2048) ≤ (9954243759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-1648293077/5000000000) ≤ Real.cos (3905/2048) ∧ Real.cos (3905/2048) ≤ (-3296586153/10000000000)) ∧ ((9441002051/10000000000) ≤ Real.sin (3905/2048) ∧ Real.sin (3905/2048) ≤ (2360250513/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-2397147239/5000000000) ≤ Real.cos (4241/2048) ∧ Real.cos (4241/2048) ≤ (-4794294477/10000000000)) ∧ ((8775804263/10000000000) ≤ Real.sin (4241/2048) ∧ Real.sin (4241/2048) ≤ (1096975533/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-2994369791/5000000000) ≤ Real.cos (1133/512) ∧ Real.cos (1133/512) ≤ (-5988739581/10000000000)) ∧ ((500527059/625000000) ≤ Real.sin (1133/512) ∧ Real.sin (1133/512) ≤ (1601686589/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-1388092537/2000000000) ≤ Real.cos (1197/512) ∧ Real.cos (1197/512) ≤ (-1735115671/2500000000)) ∧ ((3599651987/5000000000) ≤ Real.sin (1197/512) ∧ Real.sin (1197/512) ≤ (287972159/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-1925889507/2500000000) ≤ Real.cos (2509/1024) ∧ Real.cos (2509/1024) ≤ (-7703558027/10000000000)) ∧ ((6376142541/10000000000) ≤ Real.sin (2509/1024) ∧ Real.sin (2509/1024) ≤ (3188071271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-8307608631/10000000000) ≤ Real.cos (5225/2048) ∧ Real.cos (5225/2048) ≤ (-830760863/1000000000)) ∧ ((5566294893/10000000000) ≤ Real.sin (5225/2048) ∧ Real.sin (5225/2048) ≤ (2783147447/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-8787546699/10000000000) ≤ Real.cos (5415/2048) ∧ Real.cos (5415/2048) ≤ (-4393773349/5000000000)) ∧ ((1193184369/2500000000) ≤ Real.sin (5415/2048) ∧ Real.sin (5415/2048) ≤ (4772737477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-183256307/200000000) ≤ Real.cos (2795/1024) ∧ Real.cos (2795/1024) ≤ (-9162815349/10000000000)) ∧ ((1001337071/2500000000) ≤ Real.sin (2795/1024) ∧ Real.sin (2795/1024) ≤ (801069657/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (103285081/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2611790333/5000000000) := imul_nn (103285081/200000000) (2611790333/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (578386457/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4687100917/10000000000) := imul_nn (578386457/1250000000) (4687100917/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (303285081/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7611790333/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (578386457/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4687100917/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (445427433/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2299945363/10000000000) := imul_nn (445427433/2000000000) (2299945363/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5143987647/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5211821097/10000000000) := imul_nn (5143987647/10000000000) (5211821097/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3478278243/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17523526029/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9771079303/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4949461007/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (123439041/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (564242659/10000000000) := imul_nn (123439041/2500000000) (564242659/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4807862881/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4867445257/10000000000) := imul_nn (4807862881/10000000000) (4867445257/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17885147379/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1130485543/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1822367773/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14766367271/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-116705921/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-127536287/2500000000) := imul_px (-116705921/2000000000) (-127536287/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2133929407/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4330500733/10000000000) := imul_nn (2133929407/5000000000) (4330500733/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8650808887/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (878881177/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9423400499/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4774217001/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1276464139/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-597750979/5000000000) := imul_px (-1276464139/10000000000) (-597750979/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (463339623/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (5906651/15625000) := imul_nn (463339623/1250000000) (5906651/15625000) hp6 hs6 (by norm_num)
  have hS6 : (3205030727/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8191060791/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11276758991/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5719281161/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1071143/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1080793/524288) := imul_nn (1071143/524288) (1080793/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4203/2048) (4825/524288) (by norm_num) hx7
  have hc7 : (-1178053581/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-284305131/625000000) := cos_encl2 _ (4203/2048) (isub (-1178053581/2500000000) (-284305131/625000000) (imul_py (-2315323129/5000000000) (-2315225081/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40784033/5000000000) (40784033/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2205063553/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8905860827/10000000000) := sin_encl2 _ (4203/2048) (iadd (2205063553/2500000000) (8905860827/10000000000) (imul_nn (2215717463/2500000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1065391/250000000) (1065391/250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-172771281/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-821331477/5000000000) := imul_px (-172771281/1000000000) (-821331477/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (637022659/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3265294991/10000000000) := imul_nn (637022659/2000000000) (3265294991/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (571897633/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3684864657/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25738631277/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5228483927/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310333/1048576) := imul_nn (2289475/1048576) (2310333/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (10429/1048576) (by norm_num) hx8
  have hc8 : (-5911991503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2875052637/5000000000) := cos_encl2 _ (1123/512) (isub (-5911991503/10000000000) (-2875052637/5000000000) (imul_py (-1166238519/2000000000) (-2915452091/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20199727/2500000000) (20199727/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065467549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (51136637/62500000) := sin_encl2 _ (1123/512) (iadd (8065467549/10000000000) (51136637/62500000) (imul_nn (812346383/1000000000) (8123865639/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-57996281/10000000000) (57996281/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2023383611/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1936263471/10000000000) := imul_px (-2023383611/10000000000) (-1936263471/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (27159277/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2800248497/10000000000) := imul_nn (27159277/100000000) (2800248497/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6137028607/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12803195157/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28454558977/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7235667033/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2419149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2440755/1048576) := imul_nn (2419149/1048576) (2440755/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2373/1024) (10803/1048576) (by norm_num) hx9
  have hc9 : (-6866993477/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6715389361/10000000000) := cos_encl2 _ (2373/1024) (isub (-6866993477/10000000000) (-6715389361/10000000000) (imul_py (-6791371633/10000000000) (-1358202241/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-18905461/2500000000) (18905461/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7269755899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1482016451/2000000000) := sin_encl2 _ (2373/1024) (iadd (7269755899/10000000000) (1482016451/2000000000) (imul_nn (3669862151/5000000000) (1835028463/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-69968403/10000000000) (69968403/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1105873783/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-425220969/2000000000) := imul_px (-1105873783/5000000000) (-425220969/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2301618329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (14916673/62500000) := imul_nn (2301618329/10000000000) (14916673/62500000) hp9 hs9 (by norm_num)
  have hS9 : (628894353/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1334636289/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15378088653/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7832333953/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2535157/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2558219/1048576) := imul_nn (2535157/1048576) (2558219/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2487/1024) (11531/1048576) (by norm_num) hx10
  have hc10 : (-7636724301/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-749242489/1000000000) := cos_encl2 _ (2487/1024) (isub (-7636724301/10000000000) (-749242489/1000000000) (imul_py (-7564803299/10000000000) (-1891086473/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-35960501/5000000000) (35960501/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6456580229/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3311676611/5000000000) := sin_encl2 _ (2487/1024) (iadd (6456580229/10000000000) (3311676611/5000000000) (imul_nn (6539768999/10000000000) (1635041113/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-8318877/1000000000) (8318877/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2329605171/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-17958691/80000000) := imul_px (-2329605171/10000000000) (-17958691/80000000) hp10 hc10 (by norm_num)
  have hi10 : (1934482677/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (505118337/2500000000) := imul_nn (1934482677/10000000000) (505118337/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (7732704477/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8432253937/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32690659983/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (833745229/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2639629/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2663667/1048576) := imul_nn (2639629/1048576) (2663667/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5179/2048) (12019/1048576) (by norm_num) hx11
  have hc11 : (-8246424049/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1622807497/2000000000) := cos_encl2 _ (5179/2048) (isub (-8246424049/10000000000) (-1622807497/2000000000) (imul_py (-8180499461/10000000000) (-8179962073/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-16481147/2500000000) (16481147/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (88395741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2922619239/5000000000) := sin_encl2 _ (5179/2048) (iadd (88395741/156250000) (2922619239/5000000000) (imul_nn (143777351/250000000) (2875735931/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11720827/1250000000) (11720827/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-598739351/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2312771731/10000000000) := imul_px (-598739351/2500000000) (-2312771731/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1612527297/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (424399021/2500000000) := imul_nn (1612527297/10000000000) (424399021/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (5337747073/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3059741103/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (428789841/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8761851311/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1367743/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1380161/524288) := imul_nn (1367743/524288) (1380161/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5367/2048) (6209/524288) (by norm_num) hx12
  have hc12 : (-4366114017/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4306864319/5000000000) := cos_encl2 _ (5367/2048) (isub (-4366114017/5000000000) (-4306864319/5000000000) (imul_py (-2168320611/2500000000) (-2168168557/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5894559/1000000000) (5894559/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2437150787/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2540040629/5000000000) := sin_encl2 _ (5367/2048) (iadd (2437150787/5000000000) (2540040629/5000000000) (imul_nn (77765889/156250000) (311085371/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-51357661/5000000000) (51357661/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2424780519/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2345886471/10000000000) := imul_px (-2424780519/10000000000) (-2345886471/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1327480653/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (705322973/5000000000) := imul_nn (1327480653/10000000000) (705322973/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1456483277/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (754719147/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35630667933/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3645805119/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2823723/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2849237/1048576) := imul_nn (2823723/1048576) (2849237/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1385/512) (12757/1048576) (by norm_num) hx13
  have hc13 : (-9113743571/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-180204021/200000000) := cos_encl2 _ (1385/512) (isub (-9113743571/10000000000) (-180204021/200000000) (imul_py (-2265576911/2500000000) (-9061636977/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-51435927/10000000000) (51435927/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (4117268849/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1084521557/2500000000) := sin_encl2 _ (1385/512) (iadd (4117268849/10000000000) (1084521557/2500000000) (imul_nn (845504219/2000000000) (2113916991/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-55126123/5000000000) (55126123/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2428398693/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-147073547/625000000) := imul_px (-2428398693/10000000000) (-147073547/625000000) hp13 hc13 (by norm_num)
  have hi13 : (134412391/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1155902933/10000000000) := imul_nn (134412391/1250000000) (1155902933/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (484567861/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1420418983/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36705967061/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37613954123/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1452621/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1465779/524288) := imul_nn (1452621/524288) (1465779/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1425/512) (6579/524288) (by norm_num) hx14
  have hc14 : (-9408645127/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4659938163/5000000000) := cos_encl2 _ (1425/512) (isub (-9408645127/10000000000) (-4659938163/5000000000) (imul_py (-4682314687/5000000000) (-9363892079/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-44015753/10000000000) (44015753/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1694938851/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1812588487/5000000000) := sin_encl2 _ (1425/512) (iadd (1694938851/5000000000) (1812588487/5000000000) (imul_nn (701477851/2000000000) (3507665421/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-117511553/10000000000) (117511553/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-120649389/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1170721271/5000000000) := imul_px (-120649389/500000000) (-1170721271/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (106455327/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (464865431/5000000000) := imul_nn (106455327/1250000000) (464865431/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1928419919/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-921023559/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37557609677/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7708736997/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1490589/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1504099/524288) := imul_nn (1490589/524288) (1504099/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5849/2048) (6755/524288) (by norm_num) hx15
  have hc15 : (-9631130793/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-149339497/156250000) := cos_encl2 _ (5849/2048) (isub (-9631130793/10000000000) (-149339497/156250000) (imul_py (-9594827489/10000000000) (-1199253889/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4537913/1250000000) (4537913/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1346909399/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (294129487/1000000000) := sin_encl2 _ (5849/2048) (iadd (1346909399/5000000000) (294129487/1000000000) (imul_nn (2817439899/10000000000) (2817673769/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-123621101/10000000000) (123621101/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1191860771/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-289503719/1250000000) := imul_px (-1191860771/5000000000) (-289503719/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (130553299/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (181993893/2500000000) := imul_nn (130553299/2000000000) (181993893/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-4312141461/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3237053311/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9552594043/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (39271660557/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3052633/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3080103/1048576) := imul_nn (3052633/1048576) (3080103/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (5989/2048) (13735/1048576) (by norm_num) hx16
  have hc16 : (-244827983/250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9735807611/10000000000) := cos_encl2 _ (5989/2048) (isub (-244827983/250000000) (-9735807611/10000000000) (imul_py (-4882441161/5000000000) (-9764044609/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-14118499/5000000000) (14118499/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (506903693/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (570903641/2500000000) := sin_encl2 _ (5989/2048) (iadd (506903693/2500000000) (570903641/2500000000) (imul_nn (10777611/50000000) (8420731/39062500) pt42.2 hd16.1 (by norm_num)) (imul_nx (-31976857/2500000000) (31976857/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2344482391/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-456163109/2000000000) := imul_px (-2344482391/10000000000) (-456163109/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (475010957/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (136674893/2500000000) := imul_nn (475010957/10000000000) (136674893/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-1664155963/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-689733607/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38685387129/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39818360129/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3119381/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3147499/1048576) := imul_nn (3119381/1048576) (3147499/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (765/256) (14059/1048576) (by norm_num) hx17
  have hc17 : (-9903183193/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9861344671/10000000000) := cos_encl2 _ (765/256) (isub (-9903183193/10000000000) (-9861344671/10000000000) (imul_py (-4941354039/5000000000) (-4940909893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-4095023/2000000000) (4095023/2000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (87154597/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (165961973/1000000000) := sin_encl2 _ (765/256) (iadd (87154597/625000000) (165961973/1000000000) (imul_nn (1526978009/10000000000) (1527115273/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-132504457/10000000000) (132504457/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-574466657/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-559516247/2500000000) := imul_px (-574466657/2500000000) (-559516247/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (79120103/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (385086767/10000000000) := imul_nn (79120103/2500000000) (385086767/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-111931131/125000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1938983461/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (39001867541/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2512715431/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3182105/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3210727/1048576) := imul_nn (3182105/1048576) (3210727/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6243/2048) (14311/1048576) (by norm_num) hx18
  have hc18 : (-1993851961/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1242864379/1250000000) := cos_encl2 _ (6243/2048) (isub (-1993851961/2000000000) (-1242864379/1250000000) (imul_py (-2489137767/2500000000) (-9955623769/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-12708737/10000000000) (12708737/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (99400383/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (266766117/2500000000) := sin_encl2 _ (6243/2048) (iadd (99400383/1250000000) (266766117/2500000000) (imul_nn (931090403/10000000000) (931177129/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-135887339/10000000000) (135887339/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1123009259/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-273757931/1250000000) := imul_px (-1123009259/5000000000) (-273757931/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (10947149/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (120201831/5000000000) := imul_nn (10947149/625000000) (120201831/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-5600254499/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2486499323/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1567080877/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (20221925279/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3241841/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3270799/1048576) := imul_nn (3241841/1048576) (3270799/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (795/256) (14479/1048576) (by norm_num) hx19
  have hc19 : (-9998463023/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997507263/2000000000) := cos_encl2 _ (795/256) (isub (-9998463023/10000000000) (-1997507263/2000000000) (imul_py (-2498369007/2500000000) (-999252331/1000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-997399/2000000000) (997399/2000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (27891703/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (487454/9765625) := sin_encl2 _ (795/256) (iadd (27891703/1250000000) (487454/9765625) (imul_nn (90281511/2500000000) (90290119/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6899621/500000000) (6899621/500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2190666213/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2138505981/10000000000) := imul_px (-2190666213/10000000000) (-2138505981/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (23888403/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (27341137/2500000000) := imul_nn (23888403/5000000000) (27341137/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-13391175211/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-12084503273/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (39224798731/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (20276607553/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (5759021091/10000000000) (6486350493/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (41186038667/10000000000) (42961062253/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-41622658047/10000000000) (-40631613639/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (5322401711/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8815799107/10000000000) := iadd (5322401711/10000000000) (8815799107/10000000000) (iadd (23472529879/5000000000) (24723706373/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-177328453/125000000) (-3172182109/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-19642963567/10000000000) (-3738613629/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (453879657/5000000000) (519481603/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (2428865493/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (6046475817/10000000000) := isub (2428865493/10000000000) (6046475817/10000000000) (isub (901358381/2000000000) (6954235131/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5322401711/10000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2428865493/10000000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (33/64) (67/128) (339/320) (3675893/16777216) (5322401711/10000000000) (2428865493/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2568182079/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5195370069/10000000000) := imul_nn (2568182079/5000000000) (5195370069/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (575262843/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (932357529/2000000000) := imul_nn (575262843/1250000000) (932357529/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7568182079/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15195370069/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (575262843/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (932357529/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2208103603/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (28503621/125000000) := imul_nn (2208103603/10000000000) (28503621/125000000) hp3 hc3 (by norm_num)
  have hi3 : (1020005219/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5167280081/10000000000) := imul_nn (1020005219/2000000000) (5167280081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17344467761/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17475659749/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9702128839/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4914533863/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (488437439/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (279082313/5000000000) := imul_nn (488437439/10000000000) (279082313/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4756072737/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2407506521/5000000000) := imul_nn (4756072737/10000000000) (2407506521/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (44582263/25000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (28854119/16000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1807275197/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (114406881/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-144059597/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-100754169/2000000000) := imul_px (-144059597/2500000000) (-100754169/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4214531593/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (171055641/400000000) := imul_nn (4214531593/10000000000) (171055641/400000000) hp5 hs5 (by norm_num)
  have hS5 : (4314166703/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1753005353/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18672733169/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18920471793/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-62936021/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1178883849/10000000000) := imul_px (-62936021/500000000) (-1178883849/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3655191659/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (465963563/1250000000) := imul_nn (3655191659/10000000000) (465963563/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1999743299/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16351169681/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5581981207/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22648180297/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (1071143/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1080793/524288) := imul_nn (1071143/524288) (1080793/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4203/2048) (4825/524288) (by norm_num) hx7
  have hc7 : (-1178053581/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-284305131/625000000) := cos_encl2 _ (4203/2048) (isub (-1178053581/2500000000) (-284305131/625000000) (imul_py (-2315323129/5000000000) (-2315225081/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40784033/5000000000) (40784033/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2205063553/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8905860827/10000000000) := sin_encl2 _ (4203/2048) (iadd (2205063553/2500000000) (8905860827/10000000000) (imul_nn (2215717463/2500000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1065391/250000000) (1065391/250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-21270573/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1617879363/10000000000) := imul_px (-21270573/125000000) (-1617879363/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (627411613/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1608014829/5000000000) := imul_nn (627411613/2000000000) (1608014829/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1787037569/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7366645159/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25464982893/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5172841991/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310333/1048576) := imul_nn (2289475/1048576) (2310333/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (10429/1048576) (by norm_num) hx8
  have hc8 : (-5911991503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2875052637/5000000000) := cos_encl2 _ (1123/512) (isub (-5911991503/10000000000) (-2875052637/5000000000) (imul_py (-1166238519/2000000000) (-2915452091/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20199727/2500000000) (20199727/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065467549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (51136637/62500000) := sin_encl2 _ (1123/512) (iadd (8065467549/10000000000) (51136637/62500000) (imul_nn (812346383/1000000000) (8123865639/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-57996281/10000000000) (57996281/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1990778043/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-952530873/5000000000) := imul_px (-1990778043/10000000000) (-952530873/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2672162153/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1377562117/5000000000) := imul_nn (2672162153/10000000000) (1377562117/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (12305522509/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3207057143/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14068572523/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28619334189/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9 : (2419149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2440755/1048576) := imul_nn (2419149/1048576) (2440755/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2373/1024) (10803/1048576) (by norm_num) hx9
  have hc9 : (-6866993477/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6715389361/10000000000) := cos_encl2 _ (2373/1024) (isub (-6866993477/10000000000) (-6715389361/10000000000) (imul_py (-6791371633/10000000000) (-1358202241/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-18905461/2500000000) (18905461/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7269755899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1482016451/2000000000) := sin_encl2 _ (2373/1024) (iadd (7269755899/10000000000) (1482016451/2000000000) (imul_nn (3669862151/5000000000) (1835028463/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-69968403/10000000000) (69968403/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-27176313/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1044959891/5000000000) := imul_px (-27176313/125000000) (-1044959891/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2262446129/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1173024063/5000000000) := imul_nn (2262446129/10000000000) (1173024063/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (10131417469/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1073830879/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1215983647/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6193076463/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10 : (2535157/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2558219/1048576) := imul_nn (2535157/1048576) (2558219/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2487/1024) (11531/1048576) (by norm_num) hx10
  have hc10 : (-7636724301/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-749242489/1000000000) := cos_encl2 _ (2487/1024) (isub (-7636724301/10000000000) (-749242489/1000000000) (imul_py (-7564803299/10000000000) (-1891086473/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-35960501/5000000000) (35960501/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6456580229/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3311676611/5000000000) := sin_encl2 _ (2487/1024) (iadd (6456580229/10000000000) (3311676611/5000000000) (imul_nn (6539768999/10000000000) (1635041113/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-8318877/1000000000) (8318877/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-457614559/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1102407459/5000000000) := imul_px (-457614559/2000000000) (-1102407459/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (474998569/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1984452197/10000000000) := imul_nn (474998569/2500000000) (1984452197/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3921672337/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (533343367/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32299585451/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2059364657/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp72 rp73 h1 h2
  have hx11 : (2639629/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2663667/1048576) := imul_nn (2639629/1048576) (2663667/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5179/2048) (12019/1048576) (by norm_num) hx11
  have hc11 : (-8246424049/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1622807497/2000000000) := cos_encl2 _ (5179/2048) (isub (-8246424049/10000000000) (-1622807497/2000000000) (imul_py (-8180499461/10000000000) (-8179962073/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-16481147/2500000000) (16481147/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (88395741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2922619239/5000000000) := sin_encl2 _ (5179/2048) (iadd (88395741/156250000) (2922619239/5000000000) (imul_nn (143777351/250000000) (2875735931/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11720827/1250000000) (11720827/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1175254391/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2269848701/10000000000) := imul_px (-1175254391/5000000000) (-2269848701/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (316520039/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (104130623/625000000) := imul_nn (316520039/2000000000) (104130623/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1373208973/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6263645171/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16941092823/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (27043691/7812500) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1492509201/5000000000) (-321845853/1250000000) hM hS11 (by norm_num)
  have e2 := imul_nn (2223518433/625000000) (9167811249/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-12927798301/5000000000) (-24968335711/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (1683919981/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (9128142461/10000000000) := iadd (1683919981/2500000000) (9128142461/10000000000) (iadd (16295638263/5000000000) (8524119543/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2883738843/5000000000) (414721819/625000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1649665151/1000000000) (-15882274521/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3481720429/2000000000) (1145436853/625000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3322762559/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5723598469/10000000000) := isub (3322762559/10000000000) (5723598469/10000000000) (isub (21649752207/10000000000) (11566100307/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1683919981/2500000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3322762559/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (67/128) (17/32) (339/320) (597759/2097152) (1683919981/2500000000) (3322762559/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (339/320) ≤ t) (h4 : t ≤ (681/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (681/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192447/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (193345/262144) := imul_nn (192447/262144) (193345/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1507/2048) (449/262144) (by norm_num) hx2
  have hc2 : (3700582841/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7424169513/10000000000) := cos_encl2 _ (1507/2048) (isub (3700582841/5000000000) (7424169513/10000000000) (imul_nn (92658277/125000000) (1482534607/2000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-5748239/5000000000) (5748239/5000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6699393143/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (672479583/1000000000) := sin_encl2 _ (1507/2048) (iadd (6699393143/10000000000) (672479583/1000000000) (imul_nn (6712089563/10000000000) (671209941/1000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-634821/500000000) (634821/500000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (128727/250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5193132413/10000000000) := imul_nn (128727/250000) (5193132413/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2330424201/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1175981877/2500000000) := imul_nn (2330424201/5000000000) (1175981877/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (378727/250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15193132413/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2330424201/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1175981877/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1220377/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1225959/1048576) := imul_nn (1220377/1048576) (1225959/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2389/2048) (2791/1048576) (by norm_num) hx3
  have hc3 : (3909198093/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3958154449/10000000000) := cos_encl2 _ (2389/2048) (isub (3909198093/10000000000) (3958154449/10000000000) (imul_nn (3933669303/10000000000) (3933683239/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-2447121/1000000000) (2447121/1000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9183306793/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2301069993/2500000000) := sin_encl2 _ (2389/2048) (iadd (9183306793/10000000000) (2301069993/2500000000) (imul_nn (4596888549/5000000000) (9193809667/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_px (-2094061/2000000000) (2094061/2000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1099801803/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2246348889/10000000000) := imul_nn (1099801803/5000000000) (2246348889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2583603371/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5223652677/10000000000) := imul_nn (2583603371/5000000000) (5223652677/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8674341803/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8719740651/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1228506893/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1985516037/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1539577/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1546759/1048576) := imul_nn (1539577/1048576) (1546759/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1507/1024) (3591/1048576) (by norm_num) hx4
  have hc4 : (955460137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (204724533/2000000000) := cos_encl2 _ (1507/1024) (isub (955460137/10000000000) (204724533/2000000000) (imul_nn (989538499/10000000000) (989544303/10000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-17039181/5000000000) (17039181/5000000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947472467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4977154249/5000000000) := sin_encl2 _ (1507/1024) (iadd (9947472467/10000000000) (4977154249/5000000000) (imul_nn (1990172261/2000000000) (497545983/500000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-1694419/5000000000) (1694419/5000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (462457311/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125211107/2500000000) := imul_nn (462457311/10000000000) (125211107/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (481472873/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4870505623/10000000000) := imul_nn (481472873/1000000000) (4870505623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17811140917/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1794032573/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7321391937/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (924880363/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (446955/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (449045/262144) := imul_nn (446955/262144) (449045/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (875/512) (1045/262144) (by norm_num) hx5
  have hc5 : (-708485103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-334498027/2500000000) := cos_encl2 _ (875/512) (isub (-708485103/5000000000) (-334498027/2500000000) (imul_py (-137748663/1000000000) (-344368921/2500000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-4935447/1250000000) (4935447/1250000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1979820461/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2477540829/2500000000) := sin_encl2 _ (875/512) (iadd (1979820461/2000000000) (2477540829/2500000000) (imul_nn (9904593461/10000000000) (61904201/62500000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-1372789/2500000000) (1372789/2500000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-617951611/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-576217301/10000000000) := imul_px (-617951611/10000000000) (-576217301/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (426312979/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2160949241/5000000000) := imul_nn (426312979/1000000000) (2160949241/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8596594653/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17364108429/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (295404901/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1911998429/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1990347/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1999157/1048576) := imul_nn (1990347/1048576) (1999157/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (487/256) (4405/1048576) (by norm_num) hx6
  have hc6 : (-3294787193/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3215315439/10000000000) := cos_encl2 _ (487/256) (isub (-3294787193/10000000000) (-3215315439/10000000000) (imul_py (-1627532839/5000000000) (-1627518477/5000000000) pt78.1 hd6.1 (by norm_num)) (imul_px (-7944303/2000000000) (7944303/2000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4720820019/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1893814423/2000000000) := sin_encl2 _ (487/256) (iadd (4720820019/5000000000) (1893814423/2000000000) (imul_nn (9455314359/10000000000) (4727698897/5000000000) pt78.2 hd6.1 (by norm_num)) (imul_nx (-13674321/10000000000) (13674321/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-81747283/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-19666627/156250000) := imul_px (-81747283/625000000) (-19666627/156250000) hp6 hc6 (by norm_num)
  have hi6 : (462001857/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3759008991/10000000000) := imul_nn (462001857/1250000000) (3759008991/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7942616389/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16105444301/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (565048213/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22878993281/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2161393/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2171151/1048576) := imul_nn (2161393/1048576) (2171151/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4231/2048) (4879/1048576) (by norm_num) hx7
  have hc7 : (-2396164471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-23551967/50000000) := cos_encl2 _ (4231/2048) (isub (-2396164471/5000000000) (-23551967/50000000) (imul_py (-4751386889/10000000000) (-4751335453/10000000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-40942053/10000000000) (40942053/10000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8776905849/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (882121729/1000000000) := sin_encl2 _ (4231/2048) (iadd (8776905849/10000000000) (882121729/1000000000) (imul_nn (8799013943/10000000000) (2199777299/2500000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-11054047/5000000000) (11054047/5000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-351417297/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-850493437/5000000000) := imul_px (-351417297/2000000000) (-850493437/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1584729807/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (404282601/1250000000) := imul_nn (1584729807/5000000000) (404282601/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (14128146293/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14404457427/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12885694067/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26113254089/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (580153/262144) := imul_nn (577479/262144) (580153/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2261/1024) (1337/262144) (by norm_num) hx8
  have hc8 : (-46801237/78125000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5908493621/10000000000) := cos_encl2 _ (2261/1024) (isub (-46801237/78125000) (-5908493621/10000000000) (imul_py (-594956467/1000000000) (-5949487287/10000000000) pt80.1 hd8.1 (by norm_num)) (imul_px (-20496833/5000000000) (20496833/5000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2001782611/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4033961761/5000000000) := sin_encl2 _ (2261/1024) (iadd (2001782611/2500000000) (4033961761/5000000000) (imul_nn (8037474713/10000000000) (8037579253/10000000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-30344269/10000000000) (30344269/10000000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-205027317/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-99479921/500000000) := imul_px (-205027317/1000000000) (-99479921/500000000) hp8 hc8 (by norm_num)
  have hi8 : (2696283537/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2761252993/10000000000) := imul_nn (2696283537/10000000000) (2761252993/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12077873123/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12414859007/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28467671671/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14437253541/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1220377/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1225959/524288) := imul_nn (1220377/524288) (1225959/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2389/1024) (2791/524288) (by norm_num) hx9
  have hc9 : (-108495813/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3433312299/5000000000) := cos_encl2 _ (2389/1024) (isub (-108495813/156250000) (-3433312299/5000000000) (imul_py (-6905227237/10000000000) (-6905129393/10000000000) pt81.1 hd9.1 (by norm_num)) (imul_px (-7700959/2000000000) (7700959/2000000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (143924903/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (454366647/625000000) := sin_encl2 _ (2389/1024) (iadd (143924903/200000000) (454366647/625000000) (imul_nn (3616502253/5000000000) (1808276749/2500000000) pt81.2 hd9.1 (by norm_num)) (imul_nx (-9189839/2500000000) (9189839/2500000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1118231907/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-434797241/2000000000) := imul_px (-1118231907/5000000000) (-434797241/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2278344689/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (468301281/2000000000) := imul_nn (2278344689/10000000000) (468301281/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9841409309/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5120436401/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (768650409/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31216013487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80293/32768) := imul_nn (79931/32768) (80293/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5007/2048) (181/32768) (by norm_num) hx10
  have hc10 : (-7704648039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-119275553/156250000) := cos_encl2 _ (5007/2048) (isub (-7704648039/10000000000) (-119275553/156250000) (imul_py (-1533840043/2000000000) (-479317701/625000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-2215489/625000000) (2215489/625000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (318748339/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (51678313/80000000) := sin_encl2 _ (5007/2048) (iadd (318748339/500000000) (51678313/80000000) (imul_nn (6417329001/10000000000) (802178363/1250000000) pt82.2 hd10.1 (by norm_num)) (imul_nx (-42362221/10000000000) (42362221/10000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1175162753/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2287145037/10000000000) := imul_px (-1175162753/5000000000) (-2287145037/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (955015067/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (49264441/250000000) := imul_nn (955015067/5000000000) (49264441/250000000) hp10 hs10 (by norm_num)
  have hS10 : (7491083803/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1590745553/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16328023247/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33186591127/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1331833/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1337735/524288) := imul_nn (1331833/524288) (1337735/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2607/1024) (2951/524288) (by norm_num) hx11
  have hc11 : (-8309172921/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-412293983/500000000) := cos_encl2 _ (2607/1024) (isub (-8309172921/10000000000) (-412293983/500000000) (imul_py (-2069397963/2500000000) (-8277460729/10000000000) pt83.1 hd11.1 (by norm_num)) (imul_px (-31581069/10000000000) (31581069/10000000000) pt83.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2782077659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (707178309/1250000000) := sin_encl2 _ (2607/1024) (iadd (2782077659/5000000000) (707178309/1250000000) (imul_nn (1122149291/2000000000) (1122167067/2000000000) pt83.2 hd11.1 (by norm_num)) (imul_nx (-46591137/10000000000) (46591137/10000000000) pt83.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2413181167/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-470070231/2000000000) := imul_px (-2413181167/10000000000) (-470070231/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (317194027/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1643051017/10000000000) := imul_nn (317194027/2000000000) (1643051017/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1269475659/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (560337661/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34242016629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1088426317/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1357067773/5000000000) (-1209968987/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18137568183/5000000000) (18530458047/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-26544992837/10000000000) (-5170772541/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7016007983/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (1757423083/2000000000) := iadd (7016007983/10000000000) (1757423083/2000000000) (iadd (1678050041/500000000) (866024453/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1075880621/2000000000) (238493717/400000000) hT hS11 (by norm_num)
  have f2 := imul_py (-8435303957/5000000000) (-16318461049/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3489134297/2000000000) (18073561187/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3624302967/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2693639677/5000000000) := isub (3624302967/10000000000) (2693639677/5000000000) (isub (10848932077/5000000000) (22832950839/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7016007983/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3624302967/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (33/64) (67/128) (681/640) (2436251/8388608) (7016007983/10000000000) (3624302967/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (681/640) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (681/640) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (773379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (776957/1048576) := imul_nn (773379/1048576) (776957/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (757/1024) (1789/1048576) (by norm_num) hx2
  have hc2 : (7378182447/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (462573929/625000000) := cos_encl2 _ (757/1024) (isub (7378182447/10000000000) (462573929/625000000) (imul_nn (7389677277/10000000000) (3694844017/5000000000) pt84.1 hd2.1 (by norm_num)) (imul_px (-1149483/1000000000) (1149483/1000000000) pt84.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (210149341/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6750004159/10000000000) := sin_encl2 _ (757/1024) (iadd (210149341/312500000) (6750004159/10000000000) (imul_nn (842173329/1250000000) (6737396439/10000000000) pt84.2 hd2.1 (by norm_num)) (imul_px (-315193/250000000) (315193/250000000) pt84.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5133090287/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2588526741/5000000000) := imul_nn (5133090287/10000000000) (2588526741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4678509587/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2360780241/5000000000) := imul_nn (4678509587/10000000000) (2360780241/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15133090287/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7588526741/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4678509587/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2360780241/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1225399/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1225399/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2399/2048) (2889/1048576) (by norm_num) hx3
  have hc3 : (482918379/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3914127957/10000000000) := cos_encl2 _ (2399/2048) (isub (482918379/1250000000) (3914127957/10000000000) (imul_nn (1944365057/5000000000) (31109959/80000000) pt85.1 hd3.1 (by norm_num)) (imul_px (-12691541/5000000000) (12691541/5000000000) pt85.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4601079163/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1844724313/2000000000) := sin_encl2 _ (2399/2048) (iadd (4601079163/5000000000) (1844724313/2000000000) (imul_nn (9212872461/10000000000) (921290743/1000000000) pt85.2 hd3.1 (by norm_num)) (imul_px (-2142827/2000000000) (2142827/2000000000) pt85.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2173804413/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (69417587/312500000) := imul_nn (2173804413/10000000000) (69417587/312500000) hp3 hc3 (by norm_num)
  have hi3 : (5177814007/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5234629501/10000000000) := imul_nn (5177814007/10000000000) (5234629501/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (173068947/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8699208133/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4928161797/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9956189983/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (773379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (776957/524288) := imul_nn (773379/524288) (776957/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (757/512) (1789/524288) (by norm_num) hx4
  have hc4 : (887515199/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (955475129/10000000000) := cos_encl2 _ (757/512) (isub (887515199/10000000000) (955475129/10000000000) (imul_nn (921492481/10000000000) (921497847/10000000000) pt86.1 hd4.1 (by norm_num)) (imul_px (-16988641/5000000000) (16988641/5000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9954249219/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980297973/5000000000) := sin_encl2 _ (757/512) (iadd (9954249219/10000000000) (4980297973/5000000000) (imul_nn (9957393597/10000000000) (622340723/625000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-1572189/5000000000) (1572189/5000000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (214785461/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (467500781/10000000000) := imul_nn (214785461/5000000000) (467500781/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2409004391/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (152299437/312500000) := imul_nn (2409004391/5000000000) (152299437/312500000) hp4 hs4 (by norm_num)
  have hS4 : (8868232811/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17865917047/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1834291547/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14829771967/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (897859/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (897859/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3515/2048) (1981/524288) (by norm_num) hx5
  have hc5 : (-37184457/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-44143669/312500000) := cos_encl2 _ (3515/2048) (isub (-37184457/250000000) (-44143669/312500000) (imul_py (-72499651/500000000) (-362495667/2500000000) pt87.1 hd5.1 (by norm_num)) (imul_px (-1869263/500000000) (1869263/500000000) pt87.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1977753641/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1237474539/1250000000) := sin_encl2 _ (3515/2048) (iadd (1977753641/2000000000) (1237474539/1250000000) (imul_nn (9894246943/10000000000) (4947158787/5000000000) pt87.2 hd5.1 (by norm_num)) (imul_nx (-2739369/5000000000) (2739369/5000000000) pt87.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-324328557/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-608346687/10000000000) := imul_px (-324328557/5000000000) (-608346687/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (170347173/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (539672169/1250000000) := imul_nn (170347173/400000000) (539672169/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (4271952127/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (431439259/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18933011701/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19147149319/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (499737/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (501991/262144) := imul_nn (499737/262144) (501991/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3913/2048) (1127/262144) (by norm_num) hx6
  have hc6 : (-421746571/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3292876273/10000000000) := cos_encl2 _ (3913/2048) (isub (-421746571/1250000000) (-3292876273/10000000000) (imul_py (-208339989/625000000) (-3333409017/10000000000) pt88.1 hd6.1 (by norm_num)) (imul_px (-5066593/1250000000) (5066593/1250000000) pt88.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1176704329/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (944238377/1000000000) := sin_encl2 _ (3913/2048) (iadd (1176704329/1250000000) (944238377/1000000000) (imul_nn (2356991409/2500000000) (4714026383/5000000000) pt88.2 hd6.1 (by norm_num)) (imul_nx (-3582751/2500000000) (3582751/2500000000) pt88.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1339391343/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-644513007/5000000000) := imul_px (-1339391343/10000000000) (-644513007/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (230315743/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3748414317/10000000000) := imul_nn (230315743/625000000) (3748414317/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3149683433/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7984272173/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22618063589/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5723890909/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1085575/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1090425/524288) := imul_nn (1085575/524288) (1090425/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2125/1024) (2425/524288) (by norm_num) hx7
  have hc7 : (-4873306673/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1198067211/2500000000) := cos_encl2 _ (2125/1024) (isub (-4873306673/10000000000) (-1198067211/2500000000) (imul_py (-4832813607/10000000000) (-483276191/1000000000) pt89.1 hd7.1 (by norm_num)) (imul_px (-20246533/5000000000) (20246533/5000000000) pt89.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2183050989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2194251057/2500000000) := sin_encl2 _ (2125/1024) (iadd (2183050989/2500000000) (2194251057/2500000000) (imul_nn (2188639317/2500000000) (2188662729/2500000000) pt89.2 hd7.1 (by norm_num)) (imul_nx (-698541/312500000) (698541/312500000) pt89.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-223347077/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-865276603/5000000000) := imul_px (-223347077/1250000000) (-865276603/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1576658577/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1609025141/5000000000) := imul_nn (1576658577/5000000000) (1609025141/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13961640549/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (711899557/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25771380743/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13056806959/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2320137/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2330871/1048576) := imul_nn (2320137/1048576) (2330871/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2271/1024) (5367/1048576) (by norm_num) hx8
  have hc8 : (-6068611677/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5986852789/10000000000) := cos_encl2 _ (2271/1024) (isub (-6068611677/10000000000) (-5986852789/10000000000) (imul_py (-94183933/156250000) (-3013846377/5000000000) pt90.1 hd8.1 (by norm_num)) (imul_px (-8167993/2000000000) (8167993/2000000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1589627763/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2002487017/2500000000) := sin_encl2 _ (2271/1024) (iadd (1589627763/2000000000) (2002487017/2500000000) (imul_nn (3989495591/5000000000) (7979095701/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-30852367/10000000000) (30852367/10000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1038493493/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1007992359/5000000000) := imul_px (-1038493493/5000000000) (-1007992359/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2676418973/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2741410849/10000000000) := imul_nn (2676418973/10000000000) (2741410849/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11884653563/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6111003211/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7111949929/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28855024767/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1225777/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231311/524288) := imul_nn (1225777/524288) (1231311/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4799/2048) (2767/524288) (by norm_num) hx9
  have hc9 : (-438551783/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3470567663/5000000000) := cos_encl2 _ (4799/2048) (isub (-438551783/625000000) (-3470567663/5000000000) (imul_py (-279161221/400000000) (-6978933329/10000000000) pt91.1 hd9.1 (by norm_num)) (imul_px (-37798003/10000000000) (37798003/10000000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7124989923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7198755201/10000000000) := sin_encl2 _ (4799/2048) (iadd (7124989923/10000000000) (7198755201/10000000000) (imul_nn (716182269/1000000000) (3580961217/5000000000) pt91.2 hd9.1 (by norm_num)) (imul_nx (-36832767/10000000000) (36832767/10000000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2260007013/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2197576441/10000000000) := imul_px (-2260007013/10000000000) (-2197576441/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (45115703/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2318602653/10000000000) := imul_nn (45115703/200000000) (2318602653/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (192492931/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10024429981/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15351792433/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1558681371/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1284555/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1290293/524288) := imul_nn (1284555/524288) (1290293/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5029/2048) (2869/524288) (by norm_num) hx10
  have hc10 : (-971544763/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7702913253/10000000000) := cos_encl2 _ (5029/2048) (isub (-971544763/1250000000) (-7702913253/10000000000) (imul_py (-1547538721/2000000000) (-967197219/1250000000) pt92.1 hd10.1 (by norm_num)) (imul_px (-34664499/10000000000) (34664499/10000000000) pt92.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6292237313/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1594254079/2500000000) := sin_encl2 _ (5029/2048) (iadd (6292237313/10000000000) (1594254079/2500000000) (imul_nn (6334579391/10000000000) (3167337119/5000000000) pt92.2 hd10.1 (by norm_num)) (imul_nx (-21171039/5000000000) (21171039/5000000000) pt92.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-118549033/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2307901663/10000000000) := imul_px (-118549033/500000000) (-2307901663/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1885243217/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1945327551/10000000000) := imul_nn (1885243217/10000000000) (1945327551/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (725366589/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3858264159/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32588828083/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33118954971/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2675449/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2687239/1048576) := imul_nn (2675449/1048576) (2687239/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5237/2048) (5895/1048576) (by norm_num) hx11
  have hc11 : (-4185549929/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8308930031/10000000000) := cos_encl2 _ (5237/2048) (isub (-4185549929/5000000000) (-8308930031/10000000000) (imul_py (-2085020211/2500000000) (-1667989809/2000000000) pt93.1 hd11.1 (by norm_num)) (imul_px (-15509507/5000000000) (15509507/5000000000) pt93.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5470547847/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1391102353/2500000000) := sin_encl2 _ (5237/2048) (iadd (5470547847/10000000000) (1391102353/2500000000) (imul_nn (689679379/1250000000) (5517522227/10000000000) pt93.2 hd11.1 (by norm_num)) (imul_nx (-9377437/2000000000) (9377437/2000000000) pt93.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-121558311/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2368322617/10000000000) := imul_px (-121558311/500000000) (-2368322617/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1559288879/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1616036653/10000000000) := imul_nn (1559288879/10000000000) (1616036653/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (482249967/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5348205701/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17074058481/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4341873953/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2590537137/10000000000) (-1149111249/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (2270983169/625000000) (37123022299/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1337141421/500000000) (-26051548787/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7002365147/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4386625507/5000000000) := iadd (7002365147/10000000000) (4386625507/5000000000) (iadd (33745193567/10000000000) (34824799801/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1026288211/2000000000) (5715894843/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-525773799/312500000) (-16273711989/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (17152177669/10000000000) (17776403183/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3628749861/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2694239371/5000000000) := isub (3628749861/10000000000) (2694239371/5000000000) (isub (5351288261/2500000000) (22540656411/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7002365147/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3628749861/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (33/64) (67/128) (171/160) (2436251/8388608) (7002365147/10000000000) (3628749861/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2 : (192493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (194323/262144) := imul_nn (192493/262144) (194323/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1511/2048) (915/262144) (by norm_num) hx2
  have hc2 : (3688012767/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7423028059/10000000000) := cos_encl2 _ (1511/2048) (isub (3688012767/5000000000) (7423028059/10000000000) (imul_nn (3699752129/5000000000) (1479909867/2000000000) pt94.1 hd2.1 (by norm_num)) (imul_px (-5869681/2500000000) (5869681/2500000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1675173939/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6752392219/10000000000) := sin_encl2 _ (1511/2048) (iadd (1675173939/2500000000) (6752392219/10000000000) (imul_nn (6726523499/10000000000) (1681641119/2500000000) pt94.2 hd2.1 (by norm_num)) (imul_px (-25827743/10000000000) (25827743/10000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (510387621/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1291073033/2500000000) := imul_nn (510387621/1000000000) (1291073033/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (927315707/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (469772251/1000000000) := imul_nn (927315707/2000000000) (469772251/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1510387621/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3791073033/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (927315707/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (469772251/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3 : (1220279/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1220279/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1197/1024) (5449/1048576) (by norm_num) hx3
  have hc3 : (3863346849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (791810353/2000000000) := cos_encl2 _ (1197/1024) (isub (3863346849/10000000000) (791810353/2000000000) (imul_nn (3911172901/10000000000) (3911225713/10000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-11956513/2500000000) (11956513/2500000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4591468373/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9223710941/10000000000) := sin_encl2 _ (1197/1024) (iadd (4591468373/5000000000) (9223710941/10000000000) (imul_nn (920326171/1000000000) (9203385977/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_px (-5081241/2500000000) (5081241/2500000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2155226541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1113828073/5000000000) := imul_nn (2155226541/10000000000) (1113828073/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5122840319/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (103798877/200000000) := imul_nn (5122840319/10000000000) (103798877/200000000) hp3 hs3 (by norm_num)
  have hS3 : (17259102751/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8695974139/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4879709427/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (247191659/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4 : (1539931/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1553573/1048576) := imul_nn (1539931/1048576) (1553573/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3021/2048) (6821/1048576) (by norm_num) hx4
  have hc4 : (890753957/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1020279137/10000000000) := cos_encl2 _ (3021/2048) (isub (890753957/10000000000) (1020279137/10000000000) (imul_nn (477753219/5000000000) (1866263/19531250) pt96.1 hd4.1 (by norm_num)) (imul_px (-64752481/10000000000) (64752481/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947817437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (622528717/625000000) := sin_encl2 _ (3021/2048) (iadd (9947817437/10000000000) (622528717/625000000) (imul_nn (199080663/200000000) (9954243759/10000000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-6215713/10000000000) (6215713/10000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5331179/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (493831003/10000000000) := imul_nn (5331179/125000000) (493831003/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4763029799/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4821017609/10000000000) := imul_nn (4763029799/10000000000) (4821017609/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17685597071/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17885779281/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14522448653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14708683969/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5 : (893763/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (893763/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3507/2048) (4029/524288) (by norm_num) hx5
  have hc5 : (-743705131/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-667606409/5000000000) := cos_encl2 _ (3507/2048) (isub (-743705131/5000000000) (-667606409/5000000000) (imul_py (-1411332377/10000000000) (-1411290703/10000000000) pt97.1 hd5.1 (by norm_num)) (imul_px (-15215577/2000000000) (15215577/2000000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (988876811/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238843973/1250000000) := sin_encl2 _ (3507/2048) (iadd (988876811/1000000000) (1238843973/1250000000) (imul_nn (9899613787/10000000000) (9899906107/10000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-10845677/10000000000) (10845677/10000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-640565901/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-567835453/10000000000) := imul_px (-640565901/10000000000) (-567835453/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4205466761/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4268149689/10000000000) := imul_nn (4205466761/10000000000) (4268149689/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1704503117/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4329485957/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9363957707/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9488416829/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6 : (1990349/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2008371/1048576) := imul_nn (1990349/1048576) (2008371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3905/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-675543593/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-401916577/1250000000) := cos_encl2 _ (3905/2048) (isub (-675543593/2000000000) (-401916577/1250000000) (imul_py (-1648293077/5000000000) (-3296464427/10000000000) pt98.1 hd6.1 (by norm_num)) (imul_px (-81131811/10000000000) (81131811/10000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2353081009/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9469331461/10000000000) := sin_encl2 _ (3905/2048) (iadd (2353081009/2500000000) (9469331461/10000000000) (imul_nn (1888130689/2000000000) (2360250513/2500000000) pt98.2 hd6.1 (by norm_num)) (imul_nx (-28329409/10000000000) (28329409/10000000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-165279883/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-620587331/5000000000) := imul_px (-165279883/1250000000) (-620587331/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1816660903/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (741371547/2000000000) := imul_nn (1816660903/5000000000) (741371547/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (7861396053/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8038384583/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1118061861/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22683691393/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (2161585/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2181199/1048576) := imul_nn (2161585/1048576) (2181199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4241/2048) (9807/1048576) (by norm_num) hx7
  have hc7 : (-4876371803/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4712007467/10000000000) := cos_encl2 _ (4241/2048) (isub (-4876371803/10000000000) (-4712007467/10000000000) (imul_py (-2397147239/5000000000) (-599260599/1250000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-3283093/400000000) (3283093/400000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8730580919/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4410321893/5000000000) := sin_encl2 _ (4241/2048) (iadd (8730580919/10000000000) (4410321893/5000000000) (imul_nn (8775420441/10000000000) (1096975533/1250000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-22419761/5000000000) (22419761/5000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-880462689/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1675897391/10000000000) := imul_px (-880462689/5000000000) (-1675897391/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3105164389/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (637051321/2000000000) := imul_nn (3105164389/10000000000) (637051321/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1745233341/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (576034871/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25466401609/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12934473999/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (582713/262144) := imul_nn (577479/262144) (582713/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1133/512) (2617/262144) (by norm_num) hx8
  have hc8 : (-6068688271/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1477123117/2500000000) := cos_encl2 _ (1133/512) (isub (-6068688271/10000000000) (-1477123117/2500000000) (imul_py (-2994369791/5000000000) (-5988441157/10000000000) pt100.1 hd8.1 (by norm_num)) (imul_px (-79948689/10000000000) (79948689/10000000000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7948247913/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8068218909/10000000000) := sin_encl2 _ (1133/512) (iadd (7948247913/10000000000) (8068218909/10000000000) (imul_nn (8008033877/10000000000) (1601686589/2000000000) pt100.2 hd8.1 (by norm_num)) (imul_nx (-14946491/2500000000) (14946491/2500000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-15965183/78125000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-489384213/2500000000) := imul_px (-15965183/78125000) (-489384213/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (263332623/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1358428293/5000000000) := imul_nn (263332623/1000000000) (1358428293/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1489790413/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12443334923/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28099727839/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3573225573/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9 : (1220279/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231177/524288) := imul_nn (1220279/524288) (1231177/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1197/512) (5449/524288) (by norm_num) hx9
  have hc9 : (-7015286079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1716316111/2500000000) := cos_encl2 _ (1197/512) (isub (-7015286079/10000000000) (-1716316111/2500000000) (imul_py (-1388092537/2000000000) (-3470043919/5000000000) pt101.1 hd9.1 (by norm_num)) (imul_px (-37411697/5000000000) (37411697/5000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (890847741/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1454287439/2000000000) := sin_encl2 _ (1197/512) (iadd (890847741/1250000000) (1454287439/2000000000) (imul_nn (1799728787/2500000000) (287972159/400000000) pt101.2 hd9.1 (by norm_num)) (imul_nx (-3606661/500000000) (3606661/500000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-5552637/25000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-213656293/1000000000) := imul_px (-5552637/25000000) (-213656293/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (22179507/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2302152799/10000000000) := imul_nn (22179507/100000000) (2302152799/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1212158563/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10306771993/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30317678539/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30887957383/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80645/32768) := imul_nn (79931/32768) (80645/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2509/1024) (357/32768) (by norm_num) hx10
  have hc10 : (-7773024669/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3816817097/5000000000) := cos_encl2 _ (2509/1024) (isub (-7773024669/10000000000) (-3816817097/5000000000) (imul_py (-1925889507/2500000000) (-1540620167/2000000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-69466641/10000000000) (69466641/10000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3145917797/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6460071077/10000000000) := sin_encl2 _ (2509/1024) (iadd (3145917797/5000000000) (6460071077/10000000000) (imul_nn (6375764129/10000000000) (3188071271/5000000000) pt102.2 hd10.1 (by norm_num)) (imul_nx (-16785707/2000000000) (16785707/2000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-145556897/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1123184469/5000000000) := imul_px (-145556897/625000000) (-1123184469/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (925757227/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1935530511/10000000000) := imul_nn (925757227/5000000000) (1935530511/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (921044769/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1612080611/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32169192993/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16411743947/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp72 rp73 h1 h2
  have hx11 : (2663161/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2687239/1048576) := imul_nn (2663161/1048576) (2687239/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5225/2048) (12039/1048576) (by norm_num) hx11
  have hc11 : (-167430337/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1030394107/1250000000) := cos_encl2 _ (5225/2048) (isub (-167430337/200000000) (-1030394107/1250000000) (imul_py (-8307608631/10000000000) (-332282443/400000000) pt103.1 hd11.1 (by norm_num)) (imul_px (-63908219/10000000000) (63908219/10000000000) pt103.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2735272997/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2830838459/5000000000) := sin_encl2 _ (5225/2048) (iadd (2735272997/5000000000) (2830838459/5000000000) (imul_nn (2782964009/5000000000) (2783147447/5000000000) pt103.2 hd11.1 (by norm_num)) (imul_nx (-11922753/1250000000) (11922753/1250000000) pt103.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2386164447/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1152983939/5000000000) := imul_px (-2386164447/10000000000) (-1152983939/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (382587329/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1613768737/10000000000) := imul_nn (382587329/2500000000) (1613768737/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (996438741/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5754435177/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33699542309/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34437256631/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp105 rp106 h1 h2
  have hx12 : (1380105/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1392375/524288) := imul_nn (1380105/524288) (1392375/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5415/2048) (6135/524288) (by norm_num) hx12
  have hc12 : (-8843395287/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8731096483/10000000000) := cos_encl2 _ (5415/2048) (isub (-8843395287/10000000000) (-8731096483/10000000000) (imul_py (-8787546699/10000000000) (-8786945071/10000000000) pt104.1 hd12.1 (by norm_num)) (imul_px (-13962147/2500000000) (13962147/2500000000) pt104.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2334791251/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1218891423/2500000000) := sin_encl2 _ (5415/2048) (iadd (2334791251/5000000000) (1218891423/2500000000) (imul_nn (4772410717/10000000000) (4772737477/10000000000) pt104.2 hd12.1 (by norm_num)) (imul_nx (-20565643/2000000000) (20565643/2000000000) pt104.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2408437153/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-36439593/156250000) := imul_px (-2408437153/10000000000) (-36439593/156250000) hp12 hc12 (by norm_num)
  have hi12 : (1247276549/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (66391319/500000000) := imul_nn (1247276549/10000000000) (66391319/500000000) hp12 hs12 (by norm_num)
  have hS12 : (321719569/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (136892049/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17473409429/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35765083011/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp108 rp109 h1 h2
  have hx13 : (712309/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (718731/262144) := imul_nn (712309/262144) (718731/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2795/1024) (3211/262144) (by norm_num) hx13
  have hc13 : (-9211876833/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9113066481/10000000000) := cos_encl2 _ (2795/1024) (isub (-9211876833/10000000000) (-9113066481/10000000000) (imul_py (-183256307/200000000) (-2290531991/2500000000) pt107.1 hd13.1 (by norm_num)) (imul_px (-49061483/10000000000) (49061483/10000000000) pt107.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1946406273/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2058791773/5000000000) := sin_encl2 _ (2795/1024) (iadd (1946406273/5000000000) (2058791773/5000000000) (imul_nn (4005047807/10000000000) (801069657/2000000000) pt107.2 hd13.1 (by norm_num)) (imul_nx (-112235261/10000000000) (112235261/10000000000) pt107.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-601462693/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-145801483/625000000) := imul_px (-601462693/2500000000) (-145801483/625000000) hp13 hc13 (by norm_num)
  have hi13 : (4982541/50000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (215076509/2000000000) := imul_nn (4982541/50000000) (215076509/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (8395289/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1089477497/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17971663529/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9210116389/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-12980103/250000000) (-39352917/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (19038731051/5000000000) (39373247563/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-7819015009/2500000000) (-1895419279/625000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3141098973/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1793566653/2000000000) := iadd (3141098973/5000000000) (1793566653/2000000000) (iadd (18779128991/5000000000) (39294541729/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35575037/2000000000) (46575163/400000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17556784367/10000000000) (-8424217279/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (64773033/50000000) (2795994617/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1523168329/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2883278421/5000000000) := isub (1523168329/5000000000) (2883278421/5000000000) (isub (17026309743/10000000000) (9360581721/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3141098973/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1523168329/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (67/128) (17/32) (171/160) (2190839/8388608) (3141098973/5000000000) (1523168329/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/20) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  rcases le_total t (339/320) with g1 | g1
  · 
    rcases le_total σ (67/128) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (67/128) with g3 | g3
    · 
      rcases le_total t (681/640) with g4 | g4
      · 
        exact bx2 σ t h1 g3 g1 g4
      · 
        exact bx3 σ t h1 g3 g4 h4
    · 
      exact bx4 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (21/20) ≤ |s.im| → |s.im| ≤ (171/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c40
end EM

#print axioms EM.RB_T120_c40.zeta_ne_zero_rect
