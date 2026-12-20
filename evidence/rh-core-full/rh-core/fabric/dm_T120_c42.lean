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

namespace RB_T120_c42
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

theorem pt0 : ((7323541827/10000000000) ≤ Real.cos (767/1024) ∧ Real.cos (767/1024) ≤ (1830885457/2500000000)) ∧ ((6809238951/10000000000) ≤ Real.sin (767/1024) ∧ Real.sin (767/1024) ≤ (851154869/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((726852979/10000000000) ≤ Real.cos (767/512) ∧ Real.cos (767/512) ≤ (36342649/500000000)) ∧ ((1994709851/2000000000) ≤ Real.sin (767/512) ∧ Real.sin (767/512) ≤ (1246693657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-835922121/5000000000) ≤ Real.cos (3561/2048) ∧ Real.cos (3561/2048) ≤ (-1671844241/10000000000)) ∧ ((9859256403/10000000000) ≤ Real.sin (3561/2048) ∧ Real.sin (3561/2048) ≤ (2464814101/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1785861903/5000000000) ≤ Real.cos (3965/2048) ∧ Real.cos (3965/2048) ≤ (-714344761/2000000000)) ∧ ((1868076969/2000000000) ≤ Real.sin (3965/2048) ∧ Real.sin (3965/2048) ≤ (4670192423/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-202814487/400000000) ≤ Real.cos (2153/1024) ∧ Real.cos (2153/1024) ≤ (-2535181087/5000000000)) ∧ ((8619247497/10000000000) ≤ Real.sin (2153/1024) ∧ Real.sin (2153/1024) ≤ (4309623749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-781888161/1250000000) ≤ Real.cos (4601/2048) ∧ Real.cos (4601/2048) ≤ (-6255105287/10000000000)) ∧ ((1560431451/2000000000) ≤ Real.sin (4601/2048) ∧ Real.sin (4601/2048) ≤ (975269657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3598003507/5000000000) ≤ Real.cos (2431/1024) ∧ Real.cos (2431/1024) ≤ (-7196007013/10000000000)) ∧ ((347194049/500000000) ≤ Real.sin (2431/1024) ∧ Real.sin (2431/1024) ≤ (6943880981/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3968892699/5000000000) ≤ Real.cos (5095/2048) ∧ Real.cos (5095/2048) ≤ (-7937785397/10000000000)) ∧ ((1520517243/2500000000) ≤ Real.sin (5095/2048) ∧ Real.sin (5095/2048) ≤ (6082068973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8521205751/10000000000) ≤ Real.cos (2653/1024) ∧ Real.cos (2653/1024) ≤ (-34084823/40000000)) ∧ ((2616727563/5000000000) ≤ Real.sin (2653/1024) ∧ Real.sin (2653/1024) ≤ (5233455127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-186457637/200000000) ≤ Real.cos (1419/512) ∧ Real.cos (1419/512) ≤ (-9322881849/10000000000)) ∧ ((3617163809/10000000000) ≤ Real.sin (1419/512) ∧ Real.sin (1419/512) ≤ (361716381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4791176263/5000000000) ≤ Real.cos (365/128) ∧ Real.cos (365/128) ≤ (-383294101/400000000)) ∧ ((1429905597/5000000000) ≤ Real.sin (365/128) ∧ Real.sin (365/128) ≤ (571962239/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4884014809/5000000000) ≤ Real.cos (749/256) ∧ Real.cos (749/256) ≤ (-9768029617/10000000000)) ∧ ((2141400801/10000000000) ≤ Real.sin (749/256) ∧ Real.sin (749/256) ≤ (1070700401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9893627831/10000000000) ≤ Real.cos (6135/2048) ∧ Real.cos (6135/2048) ≤ (-989362783/1000000000)) ∧ ((1454691843/10000000000) ≤ Real.sin (6135/2048) ∧ Real.sin (6135/2048) ≤ (363672961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((36944669/100000000) ≤ Real.cos (1221/1024) ∧ Real.cos (1221/1024) ≤ (3694466901/10000000000)) ∧ ((4646259633/5000000000) ≤ Real.sin (1221/1024) ∧ Real.sin (1221/1024) ≤ (9292519267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((331765049/5000000000) ≤ Real.cos (3081/2048) ∧ Real.cos (3081/2048) ≤ (663530099/10000000000)) ∧ ((4988981053/5000000000) ≤ Real.sin (3081/2048) ∧ Real.sin (3081/2048) ≤ (9977962107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-1748817879/10000000000) ≤ Real.cos (3577/2048) ∧ Real.cos (3577/2048) ≤ (-874408939/5000000000)) ∧ ((4922947187/5000000000) ≤ Real.sin (3577/2048) ∧ Real.sin (3577/2048) ≤ (15753431/16000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-3649132357/10000000000) ≤ Real.cos (1991/1024) ∧ Real.cos (1991/1024) ≤ (-912283089/2500000000)) ∧ ((9310415299/10000000000) ≤ Real.sin (1991/1024) ∧ Real.sin (1991/1024) ≤ (93104153/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-5150106551/10000000000) ≤ Real.cos (4325/2048) ∧ Real.cos (4325/2048) ≤ (-103002131/200000000)) ∧ ((2142959439/2500000000) ≤ Real.sin (4325/2048) ∧ Real.sin (4325/2048) ≤ (8571837757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-726682937/1000000000) ≤ Real.cos (4883/2048) ∧ Real.cos (4883/2048) ≤ (-7266829369/10000000000)) ∧ ((3434865023/5000000000) ≤ Real.sin (4883/2048) ∧ Real.sin (4883/2048) ≤ (6869730047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-4001330441/5000000000) ≤ Real.cos (5117/2048) ∧ Real.cos (5117/2048) ≤ (-8002660881/10000000000)) ∧ ((2998225259/5000000000) ≤ Real.sin (5117/2048) ∧ Real.sin (5117/2048) ≤ (5996450519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-9024799407/10000000000) ≤ Real.cos (2761/1024) ∧ Real.cos (2761/1024) ≤ (-4512399703/5000000000)) ∧ ((86146377/200000000) ≤ Real.sin (2761/1024) ∧ Real.sin (2761/1024) ≤ (4307318851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2404136883/2500000000) ≤ Real.cos (5865/2048) ∧ Real.cos (5865/2048) ≤ (-9616547531/10000000000)) ∧ ((2742628953/10000000000) ≤ Real.sin (5865/2048) ∧ Real.sin (5865/2048) ≤ (1371314477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-9794427489/10000000000) ≤ Real.cos (3009/1024) ∧ Real.cos (3009/1024) ≤ (-306075859/312500000)) ∧ ((100861169/500000000) ≤ Real.sin (3009/1024) ∧ Real.sin (3009/1024) ≤ (2017223381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-4955972781/5000000000) ≤ Real.cos (3081/1024) ∧ Real.cos (3081/1024) ≤ (-9911945561/10000000000)) ∧ ((264827127/2000000000) ≤ Real.sin (3081/1024) ∧ Real.sin (3081/1024) ≤ (331033909/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-4988819953/5000000000) ≤ Real.cos (6297/2048) ∧ Real.cos (6297/2048) ≤ (-1995527981/2000000000)) ∧ ((334178813/5000000000) ≤ Real.sin (6297/2048) ∧ Real.sin (6297/2048) ≤ (668357627/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1031247063/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (51868293/100000000) := imul_nn (1031247063/2000000000) (51868293/100000000) hp2 hc2 (by norm_num)
  have hi2 : (2396463431/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2411894607/5000000000) := imul_nn (2396463431/5000000000) (2411894607/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3031247063/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (151868293/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2396463431/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2411894607/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2138770327/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2175597691/10000000000) := imul_nn (2138770327/10000000000) (2175597691/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (665625923/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5359082919/10000000000) := imul_nn (665625923/1250000000) (5359082919/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8647502821/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17362426991/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5058967123/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10182872133/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (68871513/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (190311703/5000000000) := imul_nn (68871513/2000000000) (190311703/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4958565581/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4988029089/10000000000) := imul_nn (4958565581/10000000000) (4988029089/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17639363207/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17743050397/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15076499827/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7585450611/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-765088611/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-362835981/5000000000) := imul_px (-765088611/10000000000) (-362835981/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2189294897/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4412148609/10000000000) := imul_nn (2189294897/5000000000) (4412148609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4218568649/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3403475687/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19455089621/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19583049831/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1474529631/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1431701397/10000000000) := imul_px (-1474529631/10000000000) (-1431701397/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (189017227/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (477432583/1250000000) := imul_nn (189017227/500000000) (477432583/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (3079948993/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7792838519/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23235434161/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4680502099/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1931420481/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-94349729/500000000) := imul_px (-1931420481/10000000000) (-94349729/500000000) hp7 hc7 (by norm_num)
  have hi7 : (201519111/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1633298117/5000000000) := imul_nn (201519111/625000000) (1633298117/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3367081121/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6849341229/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26459739937/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26669106729/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2225483551/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-43594757/200000000) := imul_px (-2225483551/10000000000) (-43594757/200000000) hp8 hc8 (by norm_num)
  have hi8 : (681254673/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2769679401/10000000000) := imul_nn (681254673/2500000000) (2769679401/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11242840933/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (359967019/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29184758629/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2943878613/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2410612191/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1183148397/5000000000) := imul_px (-2410612191/10000000000) (-1183148397/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2282544271/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (72718867/312500000) := imul_nn (2282544271/10000000000) (72718867/312500000) hp9 hs9 (by norm_num)
  have hS9 : (4416114371/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4576323907/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (314673029/100000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15882894937/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-630169893/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2477197707/10000000000) := imul_px (-630169893/2500000000) (-2477197707/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (378489599/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1937063157/10000000000) := imul_nn (378489599/2000000000) (1937063157/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (631154917/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6675450107/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6671950179/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33702853031/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1355373/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355373/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2653/1024) (2963/524288) (by norm_num) hx11
  have hc11 : (-8550782487/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491492933/10000000000) := cos_encl2 _ (2653/1024) (isub (-8550782487/10000000000) (-8491492933/10000000000) (imul_py (-8521205751/10000000000) (-8521069669/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-924273/312500000) (924273/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (162037943/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (422529/800000) := sin_encl2 _ (2653/1024) (iadd (162037943/312500000) (422529/800000) (imul_nn (5233371549/10000000000) (5233455127/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-48157373/10000000000) (48157373/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-322269871/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2536410751/10000000000) := imul_px (-322269871/1250000000) (-2536410751/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1548824581/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1592466731/10000000000) := imul_nn (1548824581/10000000000) (1592466731/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1866695101/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1034759839/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8727143869/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17647659881/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2809177/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2821799/1048576) := imul_nn (2809177/1048576) (2821799/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5499/2048) (6311/1048576) (by norm_num) hx12
  have hc12 : (-4501195327/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4474581487/5000000000) := cos_encl2 _ (5499/2048) (isub (-4501195327/5000000000) (-4474581487/5000000000) (imul_py (-89758581/100000000) (-1121961941/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13266277/5000000000) (13266277/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354295531/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4462420271/10000000000) := sin_encl2 _ (5499/2048) (iadd (4354295531/10000000000) (4462420271/10000000000) (imul_nn (2204158989/5000000000) (4305076/9765625) pt30.2 hd12.1 (by norm_num)) (imul_nx (-54022447/10000000000) (54022447/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2598767897/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-127922229/500000000) := imul_px (-2598767897/10000000000) (-127922229/500000000) hp12 hc12 (by norm_num)
  have hi12 : (1244834163/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (322047637/2500000000) := imul_nn (1244834163/10000000000) (322047637/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (226924461/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (197574347/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36153409639/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3658351031/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (181229/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182035/65536) := imul_nn (181229/65536) (182035/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1419/512) (403/65536) (by norm_num) hx13
  have hc13 : (-9345124847/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1860092517/2000000000) := cos_encl2 _ (1419/512) (isub (-9345124847/10000000000) (-1860092517/2000000000) (imul_py (-186457637/200000000) (-4661352791/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-22242997/10000000000) (22242997/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (444970787/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3674492933/10000000000) := sin_encl2 _ (1419/512) (iadd (444970787/1250000000) (3674492933/10000000000) (imul_nn (3617095419/10000000000) (361716381/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57329123/10000000000) (57329123/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-647968171/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-638441761/2500000000) := imul_px (-647968171/2500000000) (-638441761/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (488729123/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1019121523/10000000000) := imul_nn (488729123/5000000000) (1019121523/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1457250379/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-243293067/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7426173577/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37602631833/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2983443/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2996717/1048576) := imul_nn (2983443/1048576) (2996717/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (365/128) (6637/1048576) (by norm_num) hx14
  have hc14 : (-4800226903/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1912811859/2000000000) := cos_encl2 _ (365/128) (isub (-4800226903/5000000000) (-1912811859/2000000000) (imul_py (-4791176263/5000000000) (-383286423/400000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-113133/62500000) (113133/62500000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2799102057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (584092609/2000000000) := sin_encl2 _ (365/128) (iadd (2799102057/10000000000) (584092609/2000000000) (imul_nn (2859753907/10000000000) (571962239/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-1213037/200000000) (1213037/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-256583059/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-632471501/2500000000) := imul_px (-256583059/1000000000) (-632471501/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (37020939/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (780527001/10000000000) := imul_nn (37020939/500000000) (780527001/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4023080969/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-109470571/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7574257333/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19191579417/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3061057/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3074751/1048576) := imul_nn (3061057/1048576) (3074751/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (749/256) (6847/1048576) (by norm_num) hx15
  have hc15 : (-1956402511/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9753838433/10000000000) := cos_encl2 _ (749/256) (isub (-1956402511/2000000000) (-9753838433/10000000000) (imul_py (-4884014809/5000000000) (-976782137/1000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-13982937/10000000000) (13982937/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2077571789/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2205184161/10000000000) := sin_encl2 _ (749/256) (iadd (2077571789/10000000000) (2205184161/10000000000) (imul_nn (535338787/2500000000) (1070700401/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-63783359/10000000000) (63783359/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1262853107/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2491928581/10000000000) := imul_px (-1262853107/5000000000) (-2491928581/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (530781861/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (22775057/400000000) := imul_nn (530781861/10000000000) (22775057/400000000) hp15 hs15 (by norm_num)
  have hS15 : (-6548787183/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5994986853/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (19201034263/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38952535259/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3134211/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3148029/1048576) := imul_nn (3134211/1048576) (3148029/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6135/2048) (6909/1048576) (by norm_num) hx16
  have hc16 : (-9903212703/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2470957049/2500000000) := cos_encl2 _ (6135/2048) (isub (-9903212703/10000000000) (-2470957049/2500000000) (imul_py (-9893627831/10000000000) (-2473353267/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1198109/1250000000) (1198109/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (277894357/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (379970081/2500000000) := sin_encl2 _ (6135/2048) (iadd (277894357/2000000000) (379970081/2500000000) (imul_nn (290932053/2000000000) (363672961/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-101857/15625000) (101857/15625000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2475804357/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1222169373/5000000000) := imul_px (-2475804357/10000000000) (-1222169373/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (21476621/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (379970263/10000000000) := imul_nn (21476621/625000000) (379970263/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-451229577/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-8439325599/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19372847231/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (19666252761/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4186696683/10000000000) (451229577/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (41772701841/10000000000) (10647432159/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (-2475804357/625000000) (-1222169373/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1586632203/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (799260447/1000000000) := iadd (1586632203/2500000000) (799260447/1000000000) (iadd (11489849631/2500000000) (23551012203/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9771940527/10000000000) (-9098647911/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-19666252761/10000000000) (-9610748431/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (21476621/39062500) (379970263/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3370032127/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (2534794937/5000000000) := isub (3370032127/10000000000) (2534794937/5000000000) (isub (1889911267/2000000000) (211352097/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1586632203/2500000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3370032127/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (1/2) (129/256) (693/640) (2097153/8388608) (1586632203/2500000000) (3370032127/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (321393319/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (161650133/312500000) := imul_nn (321393319/625000000) (161650133/312500000) hp2 hc2 (by norm_num)
  have hi2 : (238998351/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (240537291/500000000) := imul_nn (238998351/500000000) (240537291/500000000) hp2 hs2 (by norm_num)
  have hS2 : (946393319/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (474150133/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (238998351/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (240537291/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1064805861/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2166281081/10000000000) := imul_nn (1064805861/5000000000) (2166281081/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (530220473/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5336133599/10000000000) := imul_nn (530220473/1000000000) (5336133599/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8635952413/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17339085337/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (40328687/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10146879419/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (171248931/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (75713567/2000000000) := imul_nn (171248931/5000000000) (75713567/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4931786849/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4961091053/10000000000) := imul_nn (4931786849/10000000000) (4961091053/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (137612521/78125000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4429413293/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15013958599/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1888496309/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-760293629/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-90140517/1250000000) := imul_px (-760293629/10000000000) (-90140517/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (435114893/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2192248341/5000000000) := imul_nn (435114893/1000000000) (2192248341/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16854109059/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4249132259/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19365107529/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9746233577/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-732122681/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-88857237/625000000) := imul_px (-732122681/5000000000) (-88857237/625000000) hp6 hc6 (by norm_num)
  have hi6 : (375397799/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (474102677/1250000000) := imul_nn (375397799/1000000000) (474102677/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (15389863697/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3893703311/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23119085519/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2328528857/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-191679501/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2996329/16000000) := imul_px (-191679501/1000000000) (-2996329/16000000) hp7 hc7 (by norm_num)
  have hi7 : (799972563/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3241860291/10000000000) := imul_nn (799972563/2500000000) (3241860291/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13473068687/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13702107619/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26318975771/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26527148861/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-441495953/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2162103679/10000000000) := imul_px (-441495953/2000000000) (-2162103679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (337871647/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1373636581/5000000000) := imul_nn (337871647/1250000000) (1373636581/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5632794461/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (577000197/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29021948947/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29274422023/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2390010547/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2346074093/10000000000) := imul_px (-2390010547/10000000000) (-2346074093/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (226303733/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2307116637/10000000000) := imul_nn (226303733/1000000000) (2307116637/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (71004627/80000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9193929847/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31284986277/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1579076933/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-156131831/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2455016107/10000000000) := imul_px (-156131831/625000000) (-2455016107/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (937751213/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (119982413/625000000) := imul_nn (937751213/5000000000) (119982413/625000000) hp10 hs10 (by norm_num)
  have hS10 : (6377469079/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (336945687/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33160488703/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8375314317/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (1355373/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355373/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2653/1024) (2963/524288) (by norm_num) hx11
  have hc11 : (-8550782487/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491492933/10000000000) := cos_encl2 _ (2653/1024) (isub (-8550782487/10000000000) (-8491492933/10000000000) (imul_py (-8521205751/10000000000) (-8521069669/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-924273/312500000) (924273/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (162037943/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (422529/800000) := sin_encl2 _ (2653/1024) (iadd (162037943/312500000) (422529/800000) (imul_nn (5233371549/10000000000) (5233455127/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-48157373/10000000000) (48157373/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2554123103/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78523851/312500000) := imul_px (-2554123103/10000000000) (-78523851/312500000) hp11 hc11 (by norm_num)
  have hi11 : (767192273/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (394405089/2500000000) := imul_nn (767192273/5000000000) (394405089/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (477918247/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1056537627/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34694873249/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4384859703/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2809177/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2821799/1048576) := imul_nn (2809177/1048576) (2821799/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5499/2048) (6311/1048576) (by norm_num) hx12
  have hc12 : (-4501195327/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4474581487/5000000000) := cos_encl2 _ (5499/2048) (isub (-4501195327/5000000000) (-4474581487/5000000000) (imul_py (-89758581/100000000) (-1121961941/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13266277/5000000000) (13266277/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354295531/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4462420271/10000000000) := sin_encl2 _ (5499/2048) (iadd (4354295531/10000000000) (4462420271/10000000000) (imul_nn (2204158989/5000000000) (4305076/9765625) pt30.2 hd12.1 (by norm_num)) (imul_nx (-54022447/10000000000) (54022447/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1286832169/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-50674611/200000000) := imul_px (-1286832169/5000000000) (-50674611/200000000) hp12 hc12 (by norm_num)
  have hi12 : (123280933/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (637873447/5000000000) := imul_nn (123280933/1000000000) (637873447/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (624840819/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (846209979/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35927682579/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18177312259/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (181229/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182035/65536) := imul_nn (181229/65536) (182035/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1419/512) (403/65536) (by norm_num) hx13
  have hc13 : (-9345124847/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1860092517/2000000000) := cos_encl2 _ (1419/512) (isub (-9345124847/10000000000) (-1860092517/2000000000) (imul_py (-186457637/200000000) (-4661352791/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-22242997/10000000000) (22242997/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (444970787/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3674492933/10000000000) := sin_encl2 _ (1419/512) (iadd (444970787/1250000000) (3674492933/10000000000) (imul_nn (3617095419/10000000000) (361716381/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57329123/10000000000) (57329123/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-513206683/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2528307931/10000000000) := imul_px (-513206683/2000000000) (-2528307931/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (241928433/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (20179231/200000000) := imul_nn (241928433/2500000000) (20179231/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1316351777/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-835887973/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36895396311/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9340896517/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (2983443/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2996717/1048576) := imul_nn (2983443/1048576) (2996717/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (365/128) (6637/1048576) (by norm_num) hx14
  have hc14 : (-4800226903/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1912811859/2000000000) := cos_encl2 _ (365/128) (isub (-4800226903/5000000000) (-1912811859/2000000000) (imul_py (-4791176263/5000000000) (-383286423/400000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-113133/62500000) (113133/62500000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2799102057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (584092609/2000000000) := sin_encl2 _ (365/128) (iadd (2799102057/10000000000) (584092609/2000000000) (imul_nn (2859753907/10000000000) (571962239/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-1213037/200000000) (1213037/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1269757973/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-78248113/312500000) := imul_px (-1269757973/5000000000) (-78248113/312500000) hp14 hc14 (by norm_num)
  have hi14 : (732825081/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (772522073/10000000000) := imul_nn (732825081/10000000000) (772522073/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3855867723/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3339827589/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2351763837/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38136108141/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1643821391/10000000000) (1912871879/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (10141981547/2500000000) (41294254597/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8888305811/2500000000) (-547736791/156250000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1331704867/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (2037992963/2500000000) := iadd (1331704867/2000000000) (2037992963/2500000000) (iadd (42211747579/10000000000) (10801781619/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4175181769/10000000000) (-3600751619/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18919084899/10000000000) (-2315017527/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (5129775567/5000000000) (5407654511/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (141185977/400000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2529391073/5000000000) := isub (141185977/400000000) (2529391073/5000000000) (isub (14344958447/10000000000) (95739583/62500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1331704867/2000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (141185977/400000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (129/256) (65/128) (693/640) (1109479/4194304) (1331704867/2000000000) (141185977/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (205661389/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5173312179/10000000000) := imul_nn (205661389/400000000) (5173312179/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2403718049/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (483954113/1000000000) := imul_nn (2403718049/5000000000) (483954113/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (605661389/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15173312179/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2403718049/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (483954113/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (263617693/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1073991599/5000000000) := imul_nn (263617693/1250000000) (1073991599/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (16675347/31250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5370996173/10000000000) := imul_nn (16675347/31250000) (5370996173/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17250476269/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17321295377/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5071773569/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10210537303/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (313607593/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (10881807/312500000) := imul_nn (313607593/10000000000) (10881807/312500000) hp4 hc4 (by norm_num)
  have hi4 : (2480460457/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4990076341/10000000000) := imul_nn (2480460457/5000000000) (4990076341/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8782041931/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17669513201/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3776117013/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3800153411/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-399553273/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-380141529/5000000000) := imul_px (-399553273/5000000000) (-380141529/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2186292709/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4406241029/10000000000) := imul_nn (2186292709/5000000000) (4406241029/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4191244329/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16909230143/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1947705347/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19606854673/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-188215923/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1463484521/10000000000) := imul_px (-188215923/1250000000) (-1463484521/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (753639703/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1903611787/5000000000) := imul_nn (753639703/2000000000) (1903611787/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3814812483/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7722872811/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4649050397/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23414078247/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-980991071/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-191648723/1000000000) := imul_px (-980991071/5000000000) (-191648723/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3206082071/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1624559213/5000000000) := imul_nn (3206082071/10000000000) (1624559213/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1329726779/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1691157299/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3306416757/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26663196673/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1126078167/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-275813919/1250000000) := imul_px (-1126078167/5000000000) (-275813919/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2703372449/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (274804671/1000000000) := imul_nn (2703372449/10000000000) (274804671/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (345159733/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (70767169/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5830941301/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29411243383/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2434196953/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2389724107/10000000000) := imul_px (-2434196953/10000000000) (-2389724107/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1128903817/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2302519437/10000000000) := imul_nn (1128903817/5000000000) (2302519437/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8610914503/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8933022933/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31412514139/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1585688141/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-635286107/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-156098659/625000000) := imul_px (-635286107/2500000000) (-156098659/625000000) hp10 hc10 (by norm_num)
  have hi10 : (18653749/100000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (95511543/500000000) := imul_nn (18653749/100000000) (95511543/500000000) hp10 hs10 (by norm_num)
  have hS10 : (242790803/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6435444389/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33277889039/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (420299921/125000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-519113761/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-102158111/400000000) := imul_px (-519113761/2000000000) (-102158111/400000000) hp11 hc11 (by norm_num)
  have hi11 : (380004869/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1563637949/10000000000) := imul_nn (380004869/2500000000) (1563637949/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (347420127/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1940745807/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6959581703/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35187631629/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2820923/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2833605/1048576) := imul_nn (2820923/1048576) (2833605/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2761/1024) (6341/1048576) (by norm_num) hx12
  have hc12 : (-2262711709/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4499293481/5000000000) := cos_encl2 _ (2761/1024) (isub (-2262711709/2500000000) (-4499293481/5000000000) (imul_py (-9024799407/10000000000) (-9024634391/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-26047429/10000000000) (26047429/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1063166221/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4361894059/10000000000) := sin_encl2 _ (2761/1024) (iadd (1063166221/2500000000) (4361894059/10000000000) (imul_nn (1076810023/2500000000) (4307318851/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-6821901/1250000000) (6821901/1250000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2612756001/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-257257423/1000000000) := imul_px (-2612756001/10000000000) (-257257423/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (151972417/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (157396389/1250000000) := imul_nn (151972417/1250000000) (157396389/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (861445269/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (163614673/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36013687851/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36446802741/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (181995/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182805/65536) := imul_nn (181995/65536) (182805/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1425/512) (405/65536) (by norm_num) hx13
  have hc13 : (-9386306079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-186855477/200000000) := cos_encl2 _ (1425/512) (isub (-9386306079/10000000000) (-186855477/200000000) (imul_py (-4682314687/5000000000) (-1872890111/2000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-4335341/2000000000) (4335341/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1724863407/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (445692131/1250000000) := sin_encl2 _ (1425/512) (iadd (1724863407/5000000000) (445692131/1250000000) (imul_nn (3507598441/10000000000) (3507665421/10000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-57871627/10000000000) (57871627/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2603294309/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2565385081/10000000000) := imul_px (-2603294309/10000000000) (-2565385081/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (947243061/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (988902581/10000000000) := imul_nn (947243061/10000000000) (988902581/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-21773113/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1256467697/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1155029091/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18717852661/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2996373/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3009387/1048576) := imul_nn (2996373/1048576) (3009387/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5865/2048) (6507/1048576) (by norm_num) hx14
  have hc14 : (-4816783539/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599342823/10000000000) := cos_encl2 _ (5865/2048) (isub (-4816783539/5000000000) (-9599342823/10000000000) (imul_py (-2404136883/2500000000) (-9616362369/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-8509773/5000000000) (8509773/5000000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1341450047/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (560461001/2000000000) := sin_encl2 _ (5865/2048) (iadd (1341450047/5000000000) (560461001/2000000000) (imul_nn (548515229/2000000000) (1371314477/5000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-59676051/10000000000) (59676051/10000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2574680489/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1269609603/5000000000) := imul_px (-2574680489/10000000000) (-1269609603/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (5544383/78125000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (9361849/125000000) := imul_nn (5544383/78125000) (9361849/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-4316529529/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3795686903/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1177206623/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19092326621/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1537185/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1544031/524288) := imul_nn (1537185/524288) (1544031/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3009/1024) (3423/524288) (by norm_num) hx15
  have hc15 : (-9807597647/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9781048581/10000000000) := cos_encl2 _ (3009/1024) (isub (-9807597647/10000000000) (-9781048581/10000000000) (imul_py (-9794427489/10000000000) (-9794218739/10000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-6585079/5000000000) (6585079/5000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (390646799/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (520292443/2500000000) := sin_encl2 _ (3009/1024) (iadd (390646799/2000000000) (520292443/2500000000) (imul_nn (1008590193/5000000000) (2017223381/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-63946391/10000000000) (63946391/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-126615613/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-62472007/250000000) := imul_px (-126615613/500000000) (-62472007/250000000) hp15 hc15 (by norm_num)
  have hi15 : (499015813/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (53735603/1000000000) := imul_nn (499015813/10000000000) (53735603/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6848841789/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6294567183/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (38169627749/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4840251159/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (787007/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (790465/262144) := imul_nn (787007/262144) (790465/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3081/1024) (1729/262144) (by norm_num) hx16
  have hc16 : (-9920679047/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1934179/1953125) := cos_encl2 _ (3081/1024) (isub (-9920679047/10000000000) (-1934179/1953125) (imul_py (-4955972781/5000000000) (-1982345993/2000000000) pt85.1 hd16.1 (by norm_num)) (imul_px (-1746697/2000000000) (1746697/2000000000) pt85.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (125873149/1000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1389510979/10000000000) := sin_encl2 _ (3081/1024) (iadd (125873149/1000000000) (1389510979/10000000000) (imul_nn (1324106833/10000000000) (331033909/2500000000) pt85.2 hd16.1 (by norm_num)) (imul_nx (-65375343/10000000000) (65375343/10000000000) pt85.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-496034189/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-489815839/2000000000) := imul_px (-496034189/2000000000) (-489815839/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (311292961/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (347377911/10000000000) := imul_nn (311292961/10000000000) (347377911/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4664506367/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4371823189/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3848092071/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39069387183/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17 : (1608431/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1615633/524288) := imul_nn (1608431/524288) (1615633/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6297/2048) (3601/524288) (by norm_num) hx17
  have hc17 : (-9982230429/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9972814037/10000000000) := cos_encl2 _ (6297/2048) (isub (-9982230429/10000000000) (-9972814037/10000000000) (imul_py (-4988819953/5000000000) (-124717557/125000000) pt86.1 hd17.1 (by norm_num)) (imul_px (-4590523/10000000000) (4590523/10000000000) pt86.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (599811813/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (29475507/400000000) := sin_encl2 _ (6297/2048) (iadd (599811813/10000000000) (29475507/400000000) (imul_nn (668341861/10000000000) (668357627/10000000000) pt86.2 hd17.1 (by norm_num)) (imul_nx (-535391/78125000) (535391/78125000) pt86.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2421047943/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-598034947/2500000000) := imul_px (-2421047943/10000000000) (-598034947/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (143874507/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (8936081/500000000) := imul_nn (143874507/10000000000) (8936081/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-11750060677/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-5567893083/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (38624795217/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (39248108803/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (2762196959/5000000000) (5875030339/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4182341107/1000000000) (10670579581/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-41157815031/10000000000) (-10166594099/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6189989957/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7890972267/10000000000) := iadd (6189989957/10000000000) (7890972267/10000000000) (iadd (11836951247/2500000000) (48557348663/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12778190987/10000000000) (-12057968457/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-9812027201/5000000000) (-9580759751/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (2445866619/10000000000) (151913377/500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (133802439/400000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2560109663/5000000000) := isub (133802439/400000000) (2560109663/5000000000) (isub (1276665703/2000000000) (1513217189/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6189989957/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (133802439/400000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (129/256) (87/80) (4069075/16777216) (6189989957/10000000000) (133802439/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (640954033/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1031864737/2000000000) := imul_nn (640954033/1250000000) (1031864737/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4794437023/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (603306893/1250000000) := imul_nn (4794437023/10000000000) (603306893/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1890954033/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3031864737/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4794437023/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (603306893/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2099910671/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2138784841/10000000000) := imul_nn (2099910671/10000000000) (2138784841/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2656630419/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1336998959/2500000000) := imul_nn (2656630419/5000000000) (1336998959/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3445508587/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8649054263/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10107697861/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (508722549/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (77978489/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (346337261/10000000000) := imul_nn (77978489/2500000000) (346337261/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2467064731/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (310195453/625000000) := imul_nn (2467064731/5000000000) (310195453/625000000) hp4 hs4 (by norm_num)
  have hS4 : (17539456891/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17644445787/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15041827323/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3784394557/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-397049183/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-377759161/5000000000) := imul_px (-397049183/5000000000) (-377759161/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (869036437/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2189313063/5000000000) := imul_nn (869036437/2000000000) (2189313063/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (669814341/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3377785493/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4846752377/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9758102177/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1495225523/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1453277241/10000000000) := imul_px (-1495225523/10000000000) (-1453277241/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3741916679/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (151226787/400000000) := imul_nn (3741916679/10000000000) (151226787/400000000) hp6 hs6 (by norm_num)
  have hS6 : (7625066501/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (964728139/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23128926187/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23296874029/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-973562623/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-950987473/5000000000) := imul_px (-973562623/5000000000) (-950987473/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3181804543/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3224514831/10000000000) := imul_nn (3181804543/10000000000) (3224514831/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3325751939/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6766837639/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2631073073/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1326069443/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2233936769/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2188660583/10000000000) := imul_px (-2233936769/10000000000) (-2188660583/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2681502053/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (681453869/2500000000) := imul_nn (2681502053/10000000000) (681453869/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11069070987/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2269002939/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28992232783/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1827950271/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-603348437/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-296162649/1250000000) := imul_px (-603348437/2500000000) (-296162649/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (69953503/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2282841579/10000000000) := imul_nn (69953503/312500000) (2282841579/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8655677239/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8975713503/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31230744879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6306009183/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2518390909/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-154700903/625000000) := imul_px (-2518390909/10000000000) (-154700903/625000000) hp10 hc10 (by norm_num)
  have hi10 : (231083969/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1893126569/10000000000) := imul_nn (231083969/1250000000) (1893126569/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (613728633/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1300099811/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33079416631/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8355793121/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-257137063/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-632535427/2500000000) := imul_px (-257137063/1000000000) (-632535427/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (752923999/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1549060341/10000000000) := imul_nn (752923999/5000000000) (1549060341/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (35659157/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3970357347/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34585264629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1398889313/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2820923/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2833605/1048576) := imul_nn (2820923/1048576) (2833605/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2761/1024) (6341/1048576) (by norm_num) hx12
  have hc12 : (-2262711709/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4499293481/5000000000) := cos_encl2 _ (2761/1024) (isub (-2262711709/2500000000) (-4499293481/5000000000) (imul_py (-9024799407/10000000000) (-9024634391/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-26047429/10000000000) (26047429/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1063166221/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4361894059/10000000000) := sin_encl2 _ (2761/1024) (iadd (1063166221/2500000000) (4361894059/10000000000) (imul_nn (1076810023/2500000000) (4307318851/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-6821901/1250000000) (6821901/1250000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2587517319/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-254772371/1000000000) := imul_px (-2587517319/10000000000) (-254772371/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (1204035167/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (62350389/500000000) := imul_nn (1204035167/10000000000) (62350389/500000000) hp12 hs12 (by norm_num)
  have hS12 : (978398381/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1422633637/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8947324949/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7243848121/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (181995/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182805/65536) := imul_nn (181995/65536) (182805/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1425/512) (405/65536) (by norm_num) hx13
  have hc13 : (-9386306079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-186855477/200000000) := cos_encl2 _ (1425/512) (isub (-9386306079/10000000000) (-186855477/200000000) (imul_py (-4682314687/5000000000) (-1872890111/2000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-4335341/2000000000) (4335341/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1724863407/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (445692131/1250000000) := sin_encl2 _ (1425/512) (iadd (1724863407/5000000000) (445692131/1250000000) (imul_nn (3507598441/10000000000) (3507665421/10000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-57871627/10000000000) (57871627/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1288670587/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-79369067/312500000) := imul_px (-1288670587/5000000000) (-79369067/312500000) hp13 hc13 (by norm_num)
  have hi13 : (937799769/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (30595121/312500000) := imul_nn (937799769/10000000000) (30595121/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-1598942793/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1117176507/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7345419913/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37198284477/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (2996373/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3009387/1048576) := imul_nn (2996373/1048576) (3009387/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5865/2048) (6507/1048576) (by norm_num) hx14
  have hc14 : (-4816783539/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599342823/10000000000) := cos_encl2 _ (5865/2048) (isub (-4816783539/5000000000) (-9599342823/10000000000) (imul_py (-2404136883/2500000000) (-9616362369/10000000000) pt83.1 hd14.1 (by norm_num)) (imul_px (-8509773/5000000000) (8509773/5000000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1341450047/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (560461001/2000000000) := sin_encl2 _ (5865/2048) (iadd (1341450047/5000000000) (560461001/2000000000) (imul_nn (548515229/2000000000) (1371314477/5000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-59676051/10000000000) (59676051/10000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1274137541/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2513177097/10000000000) := imul_px (-1274137541/5000000000) (-2513177097/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (70240257/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (37063343/500000000) := imul_nn (70240257/1000000000) (37063343/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-33177743/80000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-907588401/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7485900427/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37939551337/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15 : (1537185/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1544031/524288) := imul_nn (1537185/524288) (1544031/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3009/1024) (3423/524288) (by norm_num) hx15
  have hc15 : (-9807597647/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9781048581/10000000000) := cos_encl2 _ (3009/1024) (isub (-9807597647/10000000000) (-9781048581/10000000000) (imul_py (-9794427489/10000000000) (-9794218739/10000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-6585079/5000000000) (6585079/5000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (390646799/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (520292443/2500000000) := sin_encl2 _ (3009/1024) (iadd (390646799/2000000000) (520292443/2500000000) (imul_nn (1008590193/5000000000) (2017223381/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-63946391/10000000000) (63946391/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-313208251/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-494517083/2000000000) := imul_px (-313208251/1250000000) (-494517083/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (12344121/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (265850851/5000000000) := imul_nn (12344121/250000000) (265850851/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6652883883/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6102939019/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1516930679/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38471253039/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1501895149/5000000000) (1650227057/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (41063787521/10000000000) (130742149/31250000) hT hI15 (by norm_num)
  have e3 := icmul (-939624753/250000000) (-1483551249/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6482587699/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8049160569/10000000000) := iadd (6482587699/10000000000) (8049160569/10000000000) (iadd (44067577819/10000000000) (22568970897/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7235011223/10000000000) (-206510583/312500000) hT hS15 (by norm_num)
  have f2 := imul_py (-4771337047/2500000000) (-4666339491/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (37032363/50000000) (797552553/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3454821211/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1267634233/2500000000) := isub (3454821211/10000000000) (1267634233/2500000000) (isub (11430346741/10000000000) (3119252383/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6482587699/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3454821211/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (129/256) (65/128) (87/80) (4286279/16777216) (6482587699/10000000000) (3454821211/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5128388809/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (20635269/40000000) := imul_nn (5128388809/10000000000) (20635269/40000000) hp2 hc2 (by norm_num)
  have hi2 : (2383521211/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2398868901/5000000000) := imul_nn (2383521211/5000000000) (2398868901/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15128388809/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (60635269/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2383521211/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2398868901/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp93 rp94 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (424098429/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (86280187/400000000) := imul_nn (424098429/2000000000) (86280187/400000000) hp3 hc3 (by norm_num)
  have hi3 : (5279499247/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (332080207/625000000) := imul_nn (5279499247/10000000000) (332080207/625000000) hp3 hs3 (by norm_num)
  have hS3 : (8624440477/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (692632877/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10046541669/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5055510557/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (340648147/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (376523381/10000000000) := imul_nn (340648147/10000000000) (376523381/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2452575971/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2467149349/5000000000) := imul_nn (2452575971/5000000000) (2467149349/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17589529101/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8846172653/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14951693611/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3761329953/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-75552883/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-716604729/10000000000) := imul_px (-75552883/1000000000) (-716604729/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2161939773/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2178509409/5000000000) := imul_nn (2161939773/5000000000) (2178509409/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16834000271/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16975740577/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19275573157/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1940233863/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp99 rp100 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1454032783/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-705899931/5000000000) := imul_px (-1454032783/10000000000) (-705899931/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3727795413/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (470795983/1250000000) := imul_nn (3727795413/10000000000) (470795983/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (30038999/19531250) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3112788143/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2300336857/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11584353247/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1902280407/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-929262307/5000000000) := imul_px (-1902280407/10000000000) (-929262307/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1587829587/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1608655929/5000000000) := imul_nn (1587829587/5000000000) (1608655929/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13477687081/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13705416101/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (818094617/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1649126147/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp103 rp104 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-273702647/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2144612511/10000000000) := imul_px (-273702647/1250000000) (-2144612511/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2681106437/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (21800381/80000000) := imul_nn (2681106437/10000000000) (21800381/80000000) hp8 hs8 (by norm_num)
  have hS8 : (2257613181/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1156080359/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28860134181/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29111065977/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1184792601/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-465204847/2000000000) := imul_px (-1184792601/5000000000) (-465204847/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (448739423/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (457479943/2000000000) := imul_nn (448739423/2000000000) (457479943/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (8918480703/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1846955871/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (121499341/39062500) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7849616423/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp107 rp108 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2475740469/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2433033797/10000000000) := imul_px (-2475740469/10000000000) (-2433033797/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (371741821/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (951264433/5000000000) := imul_nn (371741821/2000000000) (951264433/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3221370117/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3400872779/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32962540401/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16650497279/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp109 rp110 h1 h2
  have hx11 : (1355373/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355373/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2653/1024) (2963/524288) (by norm_num) hx11
  have hc11 : (-8550782487/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491492933/10000000000) := cos_encl2 _ (2653/1024) (isub (-8550782487/10000000000) (-8491492933/10000000000) (imul_py (-8521205751/10000000000) (-8521069669/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-924273/312500000) (924273/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (162037943/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (422529/800000) := sin_encl2 _ (2653/1024) (iadd (162037943/312500000) (422529/800000) (imul_nn (5233371549/10000000000) (5233455127/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-48157373/10000000000) (48157373/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2530310471/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2489336893/10000000000) := imul_px (-2530310471/10000000000) (-2489336893/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (380019893/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (781455933/5000000000) := imul_nn (380019893/2500000000) (781455933/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3912429763/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (862481733/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34482619973/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4357988303/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12 : (2809177/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2821799/1048576) := imul_nn (2809177/1048576) (2821799/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5499/2048) (6311/1048576) (by norm_num) hx12
  have hc12 : (-4501195327/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4474581487/5000000000) := cos_encl2 _ (5499/2048) (isub (-4501195327/5000000000) (-4474581487/5000000000) (imul_py (-89758581/100000000) (-1121961941/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-13266277/5000000000) (13266277/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354295531/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4462420271/10000000000) := sin_encl2 _ (5499/2048) (iadd (4354295531/10000000000) (4462420271/10000000000) (imul_nn (2204158989/5000000000) (4305076/9765625) pt30.2 hd12.1 (by norm_num)) (imul_nx (-54022447/10000000000) (54022447/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1274401657/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2509255489/10000000000) := imul_px (-1274401657/5000000000) (-2509255489/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1220900769/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1263423463/10000000000) := imul_nn (1220900769/10000000000) (1263423463/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1363626449/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (225394147/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17851760371/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36127329887/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-443744727/5000000000) (-665833227/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38492858299/10000000000) (19559562197/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3823204971/1250000000) (-7527766467/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7019729077/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8342225299/10000000000) := iadd (7019729077/10000000000) (8342225299/10000000000) (iadd (7521073769/2000000000) (38453291167/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (294031953/2000000000) (1952476799/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-17781420179/10000000000) (-17433359737/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (3662702307/2500000000) (3790270389/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1871218973/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (20332351/40000000) := isub (1871218973/5000000000) (20332351/40000000) (isub (9451759751/5000000000) (9866948489/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7019729077/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1871218973/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (65/128) (131/256) (693/640) (1187513/4194304) (7019729077/10000000000) (1871218973/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (69/64) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp113 rp114 h1 h2
  have hx2 : (48975/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (49201/65536) := imul_nn (48975/65536) (49201/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (113/65536) (by norm_num) hx2
  have hc2 : (1827947539/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1833820653/2500000000) := cos_encl2 _ (767/1024) (isub (1827947539/2500000000) (1833820653/2500000000) (imul_nn (366176547/500000000) (1830885457/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-733799/625000000) (733799/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3398300631/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821866519/10000000000) := sin_encl2 _ (767/1024) (iadd (3398300631/5000000000) (6821866519/10000000000) (imul_nn (6809228829/10000000000) (851154869/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12627567/10000000000) (12627567/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1022904399/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5144868281/10000000000) := imul_nn (1022904399/2000000000) (5144868281/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (594269083/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4784765159/10000000000) := imul_nn (594269083/1250000000) (4784765159/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3022904399/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15144868281/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (594269083/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4784765159/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2111411597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2147767799/10000000000) := imul_nn (2111411597/10000000000) (2147767799/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (657111367/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6613163/12500000) := imul_nn (657111367/1250000000) (6613163/12500000) hp3 hs3 (by norm_num)
  have hS3 : (2153241699/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (216157951/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (25027609/25000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10075295559/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp117 rp118 h1 h2
  have hx4 : (48975/32768) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (49201/32768) := imul_nn (48975/32768) (49201/32768) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (113/32768) (by norm_num) hx4
  have hc4 : (21639219/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (761246629/10000000000) := cos_encl2 _ (767/512) (isub (21639219/312500000) (761246629/10000000000) (imul_nn (726848657/10000000000) (36342649/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34393649/10000000000) (34393649/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (623186463/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976055799/10000000000) := sin_encl2 _ (767/512) (iadd (623186463/625000000) (9976055799/10000000000) (imul_nn (9973489951/10000000000) (1246693657/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2506543/10000000000) (2506543/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (169404231/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (374489907/10000000000) := imul_nn (169404231/5000000000) (374489907/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4878661453/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4907650241/10000000000) := imul_nn (4878661453/10000000000) (4907650241/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8782371027/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17667125987/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14889705053/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (74914729/50000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp119 rp120 h1 h2
  have hx5 : (909545/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (909545/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3561/2048) (2071/524288) (by norm_num) hx5
  have hc5 : (-1710789479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-40822149/250000000) := cos_encl2 _ (3561/2048) (isub (-1710789479/10000000000) (-40822149/250000000) (imul_py (-835922121/5000000000) (-1671831197/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38945237/10000000000) (38945237/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9852575499/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2466465097/2500000000) := sin_encl2 _ (3561/2048) (iadd (9852575499/10000000000) (2466465097/2500000000) (imul_nn (9859179483/10000000000) (2464814101/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-412749/625000000) (412749/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-750793807/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-142422729/2000000000) := imul_px (-750793807/10000000000) (-142422729/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (859356211/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (865942533/2000000000) := imul_nn (859356211/2000000000) (865942533/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (16813948247/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8477506171/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4796621527/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3862531693/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6 : (253197/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (254323/131072) := imul_nn (253197/131072) (254323/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3965/2048) (563/131072) (by norm_num) hx6
  have hc6 : (-180592201/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3531570641/10000000000) := cos_encl2 _ (3965/2048) (isub (-180592201/500000000) (-3531570641/10000000000) (imul_py (-1785861903/5000000000) (-714338171/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20060107/5000000000) (20060107/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4662478439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9355726647/10000000000) := sin_encl2 _ (3965/2048) (iadd (4662478439/5000000000) (9355726647/10000000000) (imul_nn (9340298679/10000000000) (4670192423/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-15341801/10000000000) (15341801/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1443891461/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-700976593/5000000000) := imul_px (-1443891461/10000000000) (-700976593/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1850897849/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (935024723/2500000000) := imul_nn (1850897849/5000000000) (935024723/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7685028393/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3888264789/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11444140903/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23052757357/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp123 rp124 h1 h2
  have hx7 : (2199843/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209501/1048576) := imul_nn (2199843/1048576) (2209501/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2153/1024) (4829/1048576) (by norm_num) hx7
  have hc7 : (-2555028169/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5030614243/10000000000) := cos_encl2 _ (2153/1024) (isub (-2555028169/5000000000) (-5030614243/10000000000) (imul_py (-202814487/400000000) (-2535154203/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39694163/10000000000) (39694163/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (859580559/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8642598003/10000000000) := sin_encl2 _ (2153/1024) (iadd (859580559/1000000000) (8642598003/10000000000) (imul_nn (1723831219/2000000000) (4309623749/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4670101/2000000000) (4670101/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-377575091/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1475561/8000000) := imul_px (-377575091/2000000000) (-1475561/8000000) hp7 hc7 (by norm_num)
  have hi7 : (315161203/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1596474437/5000000000) := imul_nn (315161203/1000000000) (1596474437/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13482181331/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6854303953/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6509973459/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26245706231/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8 : (1175201/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175201/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4601/2048) (2655/524288) (by norm_num) hx8
  have hc8 : (-786826937/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-49724119/80000000) := cos_encl2 _ (4601/2048) (isub (-786826937/1250000000) (-49724119/80000000) (imul_py (-781888161/1250000000) (-6255025083/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-617347/156250000) (617347/156250000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3885190647/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (979229147/1250000000) := sin_encl2 _ (4601/2048) (iadd (3885190647/5000000000) (979229147/1250000000) (imul_nn (3901028607/5000000000) (975269657/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-395949/125000000) (395949/125000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-217190741/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-132953929/625000000) := imul_px (-217190741/1000000000) (-132953929/625000000) hp8 hc8 (by norm_num)
  have hi8 : (2659416621/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (108120093/400000000) := imul_nn (2659416621/10000000000) (108120093/400000000) hp8 hs8 (by norm_num)
  have hS8 : (11310273921/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5790672521/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28699310457/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7237177139/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9 : (1241967/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1247377/524288) := imul_nn (1241967/524288) (1247377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2431/1024) (2705/524288) (by norm_num) hx9
  have hc9 : (-3615916561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160085129/10000000000) := cos_encl2 _ (2431/1024) (isub (-3615916561/5000000000) (-7160085129/10000000000) (imul_py (-3598003507/5000000000) (-7195911237/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-8956527/2500000000) (8956527/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3453330819/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3490503951/5000000000) := sin_encl2 _ (2431/1024) (iadd (3453330819/5000000000) (3490503951/5000000000) (imul_nn (6943788559/10000000000) (6943880981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-37126921/10000000000) (37126921/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1174667217/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2306145513/10000000000) := imul_px (-1174667217/5000000000) (-2306145513/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (111226099/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1133925657/5000000000) := imul_nn (111226099/500000000) (1133925657/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8960939487/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9275199529/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30923832437/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3121655987/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp129 rp130 h1 h2
  have hx10 : (2602899/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2602899/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5095/2048) (5741/1048576) (by norm_num) hx10
  have hc10 : (-1594216999/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1976091707/2500000000) := cos_encl2 _ (5095/2048) (isub (-1594216999/2000000000) (-1976091707/2500000000) (imul_py (-3968892699/5000000000) (-317506657/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-33299597/10000000000) (33299597/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3019259043/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (61255287/100000000) := sin_encl2 _ (5095/2048) (iadd (3019259043/5000000000) (61255287/100000000) (imul_nn (6081977813/10000000000) (6082068973/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-43459727/10000000000) (43459727/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1226786307/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2411247953/10000000000) := imul_px (-1226786307/5000000000) (-2411247953/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (115129117/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (377098713/2000000000) := imul_nn (115129117/625000000) (377098713/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (6507366873/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (857993947/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32765898309/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6620410687/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp131 rp132 h1 h2
  have hx11 : (1355373/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355373/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2653/1024) (2963/524288) (by norm_num) hx11
  have hc11 : (-8550782487/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491492933/10000000000) := cos_encl2 _ (2653/1024) (isub (-8550782487/10000000000) (-8491492933/10000000000) (imul_py (-8521205751/10000000000) (-8521069669/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-924273/312500000) (924273/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (162037943/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (422529/800000) := sin_encl2 _ (2653/1024) (iadd (162037943/312500000) (422529/800000) (imul_nn (5233371549/10000000000) (5233455127/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-48157373/10000000000) (48157373/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-626680141/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2466128697/10000000000) := imul_px (-626680141/2500000000) (-2466128697/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (376476951/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1548340949/10000000000) := imul_nn (376476951/2500000000) (1548340949/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4000646309/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4397822879/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34271806113/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2165649649/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2147374453/10000000000) (-387562611/2000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (7389858193/2000000000) (37519880169/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6893481551/2500000000) (-27127415667/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (1806997577/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8454651447/10000000000) := iadd (1806997577/2500000000) (8454651447/10000000000) (iadd (1087559891/312500000) (17791033557/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4313196801/10000000000) (4762017587/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-16919137883/10000000000) (-3320081217/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (4141246461/2500000000) (17031750439/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3881852447/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2558084813/5000000000) := isub (3881852447/10000000000) (2558084813/5000000000) (isub (10456801443/5000000000) (2168115547/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1806997577/2500000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3881852447/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (131/256) (33/64) (693/640) (1229589/4194304) (1806997577/2500000000) (3881852447/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5113767611/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (514537313/1000000000) := imul_nn (5113767611/10000000000) (514537313/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (47814733/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (601675581/1250000000) := imul_nn (47814733/100000000) (601675581/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15113767611/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1514537313/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (47814733/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (601675581/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp93 rp94 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1045459141/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2129626179/10000000000) := imul_nn (1045459141/5000000000) (2129626179/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (529050801/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5325094753/10000000000) := imul_nn (529050801/1000000000) (5325094753/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17204685893/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17274999309/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1007198131/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10138499401/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (155114707/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (86116717/2500000000) := imul_nn (155114707/5000000000) (86116717/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4907481903/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4936323897/10000000000) := imul_nn (4907481903/10000000000) (4936323897/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17514915307/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17619466177/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14979463213/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7537411649/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-789121711/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-750783361/10000000000) := imul_px (-789121711/10000000000) (-750783361/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (863590039/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4351185053/10000000000) := imul_nn (863590039/2000000000) (4351185053/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4181448399/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (263573169/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (603044169/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19426008351/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp99 rp100 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1484796867/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-721570591/5000000000) := imul_px (-1484796867/10000000000) (-721570591/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (148632729/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3754300877/10000000000) := imul_nn (148632729/400000000) (3754300877/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15240996729/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7712770817/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23013231633/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5795077307/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1932380973/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-377514459/2000000000) := imul_px (-1932380973/10000000000) (-377514459/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3157710419/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (200006109/625000000) := imul_nn (3157710419/10000000000) (200006109/625000000) hp7 hs7 (by norm_num)
  have hS7 : (3327153939/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13537969339/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6542735513/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6595101743/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp103 rp104 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1107932071/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542738643/2500000000) := imul_px (-1107932071/5000000000) (-542738643/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (664952253/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2703763533/10000000000) := imul_nn (664952253/2500000000) (2703763533/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5546375807/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11367014767/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3603843883/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5816834101/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-299096071/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-73407901/312500000) := imul_px (-299096071/1250000000) (-73407901/312500000) hp9 hc9 (by norm_num)
  have hi9 : (2219381477/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (452666423/2000000000) := imul_nn (2219381477/10000000000) (452666423/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (4349991523/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1803592387/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31050132541/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1567375131/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp107 rp108 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1247920237/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1226525641/5000000000) := imul_px (-1247920237/5000000000) (-1226525641/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (916059337/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (93808747/500000000) := imul_nn (916059337/5000000000) (93808747/500000000) hp10 hs10 (by norm_num)
  have hS10 : (1551035643/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6564910653/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6576450243/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (830591939/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp109 rp110 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-636849299/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-50131067/200000000) := imul_px (-636849299/2500000000) (-50131067/200000000) hp11 hc11 (by norm_num)
  have hi11 : (1491809069/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1534618123/10000000000) := imul_nn (1491809069/10000000000) (1534618123/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (114273293/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4058357303/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8593515071/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34758295683/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12 : (2820923/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2833605/1048576) := imul_nn (2820923/1048576) (2833605/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2761/1024) (6341/1048576) (by norm_num) hx12
  have hc12 : (-2262711709/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4499293481/5000000000) := cos_encl2 _ (2761/1024) (isub (-2262711709/2500000000) (-4499293481/5000000000) (imul_py (-9024799407/10000000000) (-9024634391/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-26047429/10000000000) (26047429/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1063166221/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4361894059/10000000000) := sin_encl2 _ (2761/1024) (iadd (1063166221/2500000000) (4361894059/10000000000) (imul_nn (1076810023/2500000000) (4307318851/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-6821901/1250000000) (6821901/1250000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1281261239/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2523113479/10000000000) := imul_px (-1281261239/5000000000) (-2523113479/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (298101139/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1234961963/10000000000) := imul_nn (298101139/2500000000) (1234961963/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (547111449/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (95952739/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (889161621/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17996628823/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13 : (181995/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182805/65536) := imul_nn (181995/65536) (182805/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1425/512) (405/65536) (by norm_num) hx13
  have hc13 : (-9386306079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-186855477/200000000) := cos_encl2 _ (1425/512) (isub (-9386306079/10000000000) (-186855477/200000000) (imul_py (-4682314687/5000000000) (-1872890111/2000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-4335341/2000000000) (4335341/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1724863407/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (445692131/1250000000) := sin_encl2 _ (1425/512) (iadd (1724863407/5000000000) (445692131/1250000000) (imul_nn (3507598441/10000000000) (3507665421/10000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-57871627/10000000000) (57871627/10000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-79738971/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2514489699/10000000000) := imul_px (-79738971/312500000) (-2514489699/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (185690089/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (24232089/250000000) := imul_nn (185690089/2000000000) (24232089/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-728712087/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7833967/80000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7298983057/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18481270603/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (478147399/10000000000) (717325961/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39517150457/10000000000) (20098381781/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1036606623/312500000) (-32688366087/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (42649287/62500000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (2056430859/2500000000) := iadd (42649287/62500000) (2056430859/2500000000) (iadd (624926529/156250000) (40914089523/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-158494879/1000000000) (-530169837/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-72770003/40000000) (-8909891427/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (2413971157/2000000000) (315017157/250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (454268473/1250000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5062305291/10000000000) := isub (454268473/1250000000) (5062305291/10000000000) (isub (1014677129/625000000) (4283040269/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (42649287/62500000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (454268473/1250000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (131/256) (87/80) (2280425/8388608) (42649287/62500000) (454268473/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp113 rp114 h1 h2
  have hx2 : (786545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (786545/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1935/1048576) (by norm_num) hx2
  have hc2 : (1822736003/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7316166521/10000000000) := cos_encl2 _ (385/512) (isub (1822736003/2500000000) (7316166521/10000000000) (imul_nn (912943631/1250000000) (1460712297/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-3151259/2500000000) (3151259/2500000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3408588029/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (427758943/625000000) := sin_encl2 _ (385/512) (iadd (3408588029/5000000000) (427758943/625000000) (imul_nn (6830653757/10000000000) (6830665389/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-13477699/10000000000) (13477699/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1274985083/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5131460513/10000000000) := imul_nn (1274985083/2500000000) (5131460513/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2384272261/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1200097411/2500000000) := imul_nn (2384272261/5000000000) (1200097411/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3774985083/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15131460513/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2384272261/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1200097411/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78327/65536) := imul_nn (77961/65536) (78327/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1221/1024) (183/65536) (by norm_num) hx3
  have hc3 : (3668504451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1860207473/5000000000) := cos_encl2 _ (1221/1024) (isub (3668504451/10000000000) (1860207473/5000000000) (imul_nn (230903281/625000000) (3694466901/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-5189609/2000000000) (5189609/2000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302835543/10000000000) := sin_encl2 _ (1221/1024) (iadd (9282166761/10000000000) (9302835543/10000000000) (imul_nn (9292483037/10000000000) (9292519267/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-2579069/2500000000) (2579069/2500000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1040982189/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (424101309/2000000000) := imul_nn (1040982189/5000000000) (424101309/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1316963139/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5302291261/10000000000) := imul_nn (1316963139/2500000000) (5302291261/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1718190471/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8625983529/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5018198539/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2020536181/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp117 rp118 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (790465/524288) := imul_nn (787007/524288) (790465/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3081/2048) (1729/524288) (by norm_num) hx4
  have hc4 : (630621107/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (696435481/10000000000) := cos_encl2 _ (3081/2048) (isub (630621107/10000000000) (696435481/10000000000) (imul_nn (663526489/10000000000) (663530099/10000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-16452691/5000000000) (16452691/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4987859827/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980150301/10000000000) := sin_encl2 _ (3081/2048) (iadd (4987859827/5000000000) (9980150301/10000000000) (imul_nn (1247238481/1250000000) (9977962107/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-1094097/5000000000) (1094097/5000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (308554007/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8565163/250000000) := imul_nn (308554007/10000000000) (8565163/250000000) hp4 hc4 (by norm_num)
  have hi4 : (305061177/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4909664503/10000000000) := imul_nn (305061177/625000000) (4909664503/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17490458717/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8797286789/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1491737591/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (234567897/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp119 rp120 h1 h2
  have hx5 : (1827373/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835475/1048576) := imul_nn (1827373/1048576) (1835475/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3577/2048) (4051/1048576) (by norm_num) hx5
  have hc5 : (-223356983/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-855383421/5000000000) := cos_encl2 _ (3577/2048) (isub (-223356983/1250000000) (-855383421/5000000000) (imul_py (-1748817879/10000000000) (-1748804827/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-7607597/2000000000) (7607597/2000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2459766157/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2463162661/2500000000) := sin_encl2 _ (3577/2048) (iadd (2459766157/2500000000) (2463162661/2500000000) (imul_nn (9845820897/10000000000) (15753431/16000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6756269/10000000000) (6756269/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-156835231/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-373039037/5000000000) := imul_px (-156835231/2000000000) (-373039037/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (134090277/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2161957731/5000000000) := imul_nn (134090277/312500000) (2161957731/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8353141281/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1053030969/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9604132387/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1933626087/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp121 rp122 h1 h2
  have hx6 : (2034377/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2034377/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1991/1024) (4407/1048576) (by norm_num) hx6
  have hc6 : (-3688262569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721993983/2000000000) := cos_encl2 _ (1991/1024) (isub (-3688262569/10000000000) (-721993983/2000000000) (imul_py (-3649132357/10000000000) (-3649100127/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_px (-9782553/2500000000) (9782553/2500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996339/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (932575203/1000000000) := sin_encl2 _ (1991/1024) (iadd (9294996339/10000000000) (932575203/1000000000) (imul_nn (9310333069/10000000000) (93104153/100000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-1533673/1000000000) (1533673/1000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-737220489/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-716537957/5000000000) := imul_px (-737220489/5000000000) (-716537957/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1844951023/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (932029017/2500000000) := imul_nn (1844951023/5000000000) (932029017/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (951990099/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1541541959/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1144908341/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11532188469/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp123 rp124 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17339/8192) := imul_nn (17261/8192) (17339/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4325/2048) (39/8192) (by norm_num) hx7
  have hc7 : (-5190914861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239877/10000000000) := cos_encl2 _ (4325/2048) (isub (-5190914861/10000000000) (-5109239877/10000000000) (imul_py (-5150106551/10000000000) (-5150048187/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-4080831/1000000000) (4080831/1000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8547222287/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8596356087/10000000000) := sin_encl2 _ (4325/2048) (iadd (8547222287/10000000000) (8596356087/10000000000) (imul_nn (8571740617/10000000000) (8571837757/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-2451833/1000000000) (2451833/1000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-479437021/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-468319743/2500000000) := imul_px (-479437021/2500000000) (-468319743/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (783449797/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1587932557/5000000000) := imul_nn (783449797/2500000000) (1587932557/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (26628187/20000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6771070309/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3253995751/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6560060513/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8 : (2360661/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2360661/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (5291/1048576) (by norm_num) hx8
  have hc8 : (-6370057487/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6291859423/10000000000) := cos_encl2 _ (4621/2048) (isub (-6370057487/10000000000) (-6291859423/10000000000) (imul_py (-3165499377/5000000000) (-1582729539/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-39058733/10000000000) (39058733/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1927164277/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7772646711/10000000000) := sin_encl2 _ (4621/2048) (iadd (1927164277/2500000000) (7772646711/10000000000) (imul_nn (7740602637/10000000000) (3870350591/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-31945529/10000000000) (31945529/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2197938073/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2153391821/10000000000) := imul_px (-2197938073/10000000000) (-2153391821/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (263829149/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1340945209/5000000000) := imul_nn (263829149/1000000000) (1340945209/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11116155427/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11388748797/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14335128749/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2892213247/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp127 rp128 h1 h2
  have hx9 : (1247319/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252777/524288) := imul_nn (1247319/524288) (1252777/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4883/2048) (2729/524288) (by norm_num) hx9
  have hc9 : (-456411711/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-180774323/250000000) := cos_encl2 _ (4883/2048) (isub (-456411711/625000000) (-180774323/250000000) (imul_py (-726682937/1000000000) (-3633365463/5000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-17879003/5000000000) (17879003/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6831812013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6907555017/10000000000) := sin_encl2 _ (4883/2048) (iadd (6831812013/10000000000) (6907555017/10000000000) (imul_nn (6869636983/10000000000) (6869730047/10000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-3782497/1000000000) (3782497/1000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-296539959/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2328977303/10000000000) := imul_px (-296539959/1250000000) (-2328977303/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (550103537/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1121994699/5000000000) := imul_nn (550103537/2500000000) (1121994699/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1748767151/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4529885747/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15435335823/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7791530467/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp129 rp130 h1 h2
  have hx10 : (2614109/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2614109/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5117/2048) (5795/1048576) (by norm_num) hx10
  have hc10 : (-4017900261/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7969399029/10000000000) := cos_encl2 _ (5117/2048) (isub (-4017900261/5000000000) (-7969399029/10000000000) (imul_py (-4001330441/5000000000) (-8002538669/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-828491/250000000) (828491/250000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952131897/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3020338783/5000000000) := sin_encl2 _ (5117/2048) (iadd (5952131897/10000000000) (3020338783/5000000000) (imul_nn (187386217/312500000) (5996450519/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-44227047/10000000000) (44227047/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2473492643/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2431086197/10000000000) := imul_px (-2473492643/10000000000) (-2431086197/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1815713537/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1859375613/10000000000) := imul_nn (1815713537/10000000000) (1859375613/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (783792889/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6628685297/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32686385183/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33025497481/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp131 rp132 h1 h2
  have hx11 : (170157/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (170899/65536) := imul_nn (170157/65536) (170899/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5329/2048) (371/65536) (by norm_num) hx11
  have hc11 : (-215213109/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1068777599/1250000000) := cos_encl2 _ (5329/2048) (isub (-215213109/250000000) (-1068777599/1250000000) (imul_py (-8579441313/10000000000) (-8579303839/10000000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-29083047/10000000000) (29083047/10000000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2544389673/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185998287/10000000000) := sin_encl2 _ (5329/2048) (iadd (2544389673/5000000000) (5185998287/10000000000) (imul_nn (642168457/1250000000) (5137429977/10000000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-4856831/1000000000) (4856831/1000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2523647991/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-496636929/2000000000) := imul_px (-2523647991/10000000000) (-496636929/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (369475217/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (760155493/5000000000) := imul_nn (369475217/2500000000) (760155493/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3746695121/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1036375163/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34164286051/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34545808467/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp135 rp136 h1 h2
  have hx12 : (2820923/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2833605/1048576) := imul_nn (2820923/1048576) (2833605/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2761/1024) (6341/1048576) (by norm_num) hx12
  have hc12 : (-2262711709/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4499293481/5000000000) := cos_encl2 _ (2761/1024) (isub (-2262711709/2500000000) (-4499293481/5000000000) (imul_py (-9024799407/10000000000) (-9024634391/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-26047429/10000000000) (26047429/10000000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1063166221/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4361894059/10000000000) := sin_encl2 _ (2761/1024) (iadd (1063166221/2500000000) (4361894059/10000000000) (imul_nn (1076810023/2500000000) (4307318851/10000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-6821901/1250000000) (6821901/1250000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1268884661/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1249370427/5000000000) := imul_px (-1268884661/5000000000) (-1249370427/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (295221559/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1223032621/10000000000) := imul_nn (295221559/2500000000) (1223032621/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1208925799/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (823379899/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35345172287/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (279444071/78125000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-804081933/10000000000) (-585573433/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38272194367/10000000000) (9724653671/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3806653983/1250000000) (-3748111281/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (701488057/1000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8328151003/10000000000) := iadd (701488057/1000000000) (8328151003/10000000000) (iadd (18734056217/5000000000) (38313041251/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (654519983/5000000000) (1790851281/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-8732627219/5000000000) (-8560158913/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (885664677/625000000) (3669097863/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (187648317/500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5085470887/10000000000) := isub (187648317/500000000) (5085470887/10000000000) (isub (575917431/312500000) (19256105719/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (701488057/1000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (187648317/500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (131/256) (33/64) (87/80) (588021/2097152) (701488057/1000000000) (187648317/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (693/640) with g2 | g2
    · 
      rcases le_total σ (129/256) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (129/256) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (693/640) with g5 | g5
    · 
      rcases le_total σ (131/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (131/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (69/64) ≤ |s.im| → |s.im| ≤ (87/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c42
end EM

#print axioms EM.RB_T120_c42.zeta_ne_zero_rect
