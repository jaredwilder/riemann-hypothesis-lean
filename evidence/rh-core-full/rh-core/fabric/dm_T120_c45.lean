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

namespace RB_T120_c45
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

theorem pt0 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3816651093/10000000000) ≤ Real.cos (2415/2048) ∧ Real.cos (2415/2048) ≤ (1908325547/5000000000)) ∧ ((1848601357/2000000000) ≤ Real.sin (2415/2048) ∧ Real.sin (2415/2048) ≤ (4621503393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((412107357/5000000000) ≤ Real.cos (381/256) ∧ Real.cos (381/256) ≤ (164842943/2000000000)) ∧ ((4982987811/5000000000) ≤ Real.sin (381/256) ∧ Real.sin (381/256) ≤ (9965975623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-156101707/1000000000) ≤ Real.cos (1769/1024) ∧ Real.cos (1769/1024) ≤ (-1561017069/10000000000)) ∧ ((2469352467/2500000000) ≤ Real.sin (1769/1024) ∧ Real.sin (1769/1024) ≤ (9877409869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1726430031/5000000000) ≤ Real.cos (3939/2048) ∧ Real.cos (3939/2048) ≤ (-3452860061/10000000000)) ∧ ((9384975087/10000000000) ≤ Real.sin (3939/2048) ∧ Real.sin (3939/2048) ≤ (586560943/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3070074437/5000000000) ≤ Real.cos (4571/2048) ∧ Real.cos (4571/2048) ≤ (-6140148873/10000000000)) ∧ ((493309027/625000000) ≤ Real.sin (4571/2048) ∧ Real.sin (4571/2048) ≤ (7892944433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7086634887/10000000000) ≤ Real.cos (2415/1024) ∧ Real.cos (2415/1024) ≤ (-3543317443/5000000000)) ∧ ((705546639/1000000000) ≤ Real.sin (2415/1024) ∧ Real.sin (2415/1024) ≤ (7055466391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3919378549/5000000000) ≤ Real.cos (2531/1024) ∧ Real.cos (2531/1024) ≤ (-7838757097/10000000000)) ∧ ((776147207/1250000000) ≤ Real.sin (2531/1024) ∧ Real.sin (2531/1024) ≤ (6209177657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((3656779751/5000000000) ≤ Real.cos (1537/2048) ∧ Real.cos (1537/2048) ≤ (7313559503/10000000000)) ∧ ((6819959487/10000000000) ≤ Real.sin (1537/2048) ∧ Real.sin (1537/2048) ≤ (106561867/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((232604699/625000000) ≤ Real.cos (609/512) ∧ Real.cos (609/512) ≤ (744335037/2000000000)) ∧ ((9281655769/10000000000) ≤ Real.sin (609/512) ∧ Real.sin (609/512) ≤ (928165577/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((348815259/5000000000) ≤ Real.cos (1537/1024) ∧ Real.cos (1537/1024) ≤ (697630519/10000000000)) ∧ ((4987817951/5000000000) ≤ Real.sin (1537/1024) ∧ Real.sin (1537/1024) ≤ (9975635903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-1710344109/10000000000) ≤ Real.cos (3569/2048) ∧ Real.cos (3569/2048) ≤ (-427586027/2500000000)) ∧ ((4926325279/5000000000) ≤ Real.sin (3569/2048) ∧ Real.sin (3569/2048) ≤ (9852650559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-1804091171/5000000000) ≤ Real.cos (3973/2048) ∧ Real.cos (3973/2048) ≤ (-3608182341/10000000000)) ∧ ((9326361573/10000000000) ≤ Real.sin (3973/2048) ∧ Real.sin (3973/2048) ≤ (4663180787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-6293127041/10000000000) ≤ Real.cos (4611/2048) ∧ Real.cos (4611/2048) ≤ (-9833011/15625000)) ∧ ((3885760931/5000000000) ≤ Real.sin (4611/2048) ∧ Real.sin (4611/2048) ≤ (7771521863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-7233199273/10000000000) ≤ Real.cos (4873/2048) ∧ Real.cos (4873/2048) ≤ (-904149909/1250000000)) ∧ ((6905130577/10000000000) ≤ Real.sin (4873/2048) ∧ Real.sin (4873/2048) ≤ (3452565289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-3985169053/5000000000) ≤ Real.cos (2553/1024) ∧ Real.cos (2553/1024) ≤ (-1594067621/2000000000)) ∧ ((3019673429/5000000000) ≤ Real.sin (2553/1024) ∧ Real.sin (2553/1024) ≤ (6039346859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-342068963/400000000) ≤ Real.cos (2659/1024) ∧ Real.cos (2659/1024) ≤ (-4275862037/5000000000)) ∧ ((2591718317/5000000000) ≤ Real.sin (2659/1024) ∧ Real.sin (2659/1024) ≤ (1036687327/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-934391601/1000000000) ≤ Real.cos (711/256) ∧ Real.cos (711/256) ≤ (-9343916009/10000000000)) ∧ ((445309471/1250000000) ≤ Real.sin (711/256) ∧ Real.sin (711/256) ≤ (3562475769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5047417027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2553080471/5000000000) := imul_nn (5047417027/10000000000) (2553080471/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1161159553/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2351944319/5000000000) := imul_nn (1161159553/2500000000) (2351944319/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15047417027/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7553080471/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1161159553/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2351944319/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (521037687/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2156209147/10000000000) := imul_nn (521037687/2500000000) (2156209147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5101147079/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2583757973/5000000000) := imul_nn (5101147079/10000000000) (2583757973/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (685262711/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17262370089/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9745785291/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1233925573/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (7176919/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (106627099/2500000000) := imul_nn (7176919/200000000) (106627099/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (471761007/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2387181459/5000000000) := imul_nn (471761007/1000000000) (2387181459/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (699616549/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3537775697/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14463395361/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7322883751/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-695945683/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-623871243/10000000000) := imul_px (-695945683/10000000000) (-623871243/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2071511037/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2102854631/5000000000) := imul_nn (2071511037/5000000000) (2102854631/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8397234021/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8532503621/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3721283487/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4712869191/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-340825003/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-642139409/5000000000) := imul_px (-340825003/2500000000) (-642139409/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3561238023/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3633964723/10000000000) := imul_nn (3561238023/10000000000) (3633964723/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1543116803/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1972591053/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11083827729/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22485441487/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1099979/524288) := imul_nn (1090357/524288) (1099979/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2139/1024) (4811/524288) (by norm_num) hx7
  have hc7 : (-5031771809/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-974424221/2000000000) := cos_encl2 _ (2139/1024) (isub (-5031771809/10000000000) (-974424221/2000000000) (imul_py (-4952050703/10000000000) (-4951842211/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39860553/5000000000) (39860553/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1080244263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (873320243/1000000000) := sin_encl2 _ (2139/1024) (iadd (1080244263/1250000000) (873320243/1000000000) (imul_nn (8687395381/10000000000) (8687761153/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-45441277/10000000000) (45441277/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-894813981/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-68268001/400000000) := imul_px (-894813981/5000000000) (-68268001/400000000) hp7 hc7 (by norm_num)
  have hi7 : (378408679/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3106099373/10000000000) := imul_nn (378408679/1250000000) (3106099373/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3410385017/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14074028399/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2519492489/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1279577043/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2329903/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2329903/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4571/2048) (10449/1048576) (by norm_num) hx8
  have hc8 : (-1243760323/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6061191273/10000000000) := cos_encl2 _ (4571/2048) (isub (-1243760323/2000000000) (-6061191273/10000000000) (imul_py (-3070074437/5000000000) (-3069922007/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-78652741/10000000000) (78652741/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (978920789/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7954130667/10000000000) := sin_encl2 _ (4571/2048) (iadd (978920789/1250000000) (7954130667/10000000000) (imul_nn (3946276273/5000000000) (7892944433/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30593117/5000000000) (30593117/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1030173463/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1975767567/10000000000) := imul_px (-1030173463/5000000000) (-1975767567/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (255279183/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2635277611/10000000000) := imul_nn (255279183/1000000000) (2635277611/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5790596571/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (378070651/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (346846459/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28226818471/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1230983/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1241977/524288) := imul_nn (1230983/524288) (1241977/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2415/1024) (5497/524288) (by norm_num) hx9
  have hc9 : (-895076163/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1753067739/2500000000) := cos_encl2 _ (2415/1024) (isub (-895076163/1250000000) (-1753067739/2500000000) (imul_py (-7086634887/10000000000) (-7086245373/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-73974417/10000000000) (73974417/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6980777381/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (17824419/25000000) := sin_encl2 _ (2415/1024) (iadd (6980777381/10000000000) (17824419/25000000) (imul_nn (705507859/1000000000) (7055466391/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-74301209/10000000000) (74301209/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2228480371/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-214517223/1000000000) := imul_px (-2228480371/10000000000) (-214517223/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (2135537813/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2218882007/10000000000) := imul_nn (2135537813/10000000000) (2218882007/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9352712771/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4976544301/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29883254533/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15222850239/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (322553/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (325383/131072) := imul_nn (322553/131072) (325383/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2531/1024) (1415/131072) (by norm_num) hx10
  have hc10 : (-1581157771/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1942817139/2500000000) := cos_encl2 _ (2531/1024) (isub (-1581157771/2000000000) (-1942817139/2500000000) (imul_py (-3919378549/5000000000) (-7838300313/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-67031757/10000000000) (67031757/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3062095899/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6293801691/10000000000) := sin_encl2 _ (2531/1024) (iadd (3062095899/5000000000) (6293801691/10000000000) (imul_nn (776101979/1250000000) (6209177657/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-42312017/5000000000) (42312017/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2326458939/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2246100689/10000000000) := imul_px (-2326458939/10000000000) (-2246100689/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1770052253/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1852094899/10000000000) := imul_nn (1770052253/10000000000) (1852094899/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (878281729/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7706987913/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15826653393/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32297795377/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1343619/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1355645/524288) := imul_nn (1343619/524288) (1355645/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (659/256) (6013/524288) (by norm_num) hx11
  have hc11 : (-339791519/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8370961321/10000000000) := cos_encl2 _ (659/256) (isub (-339791519/400000000) (-8370961321/10000000000) (imul_py (-8433151963/10000000000) (-8432597333/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-15409003/2500000000) (15409003/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2638560227/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1367727911/2500000000) := sin_encl2 _ (659/256) (iadd (2638560227/5000000000) (1367727911/2500000000) (imul_nn (1343459831/2500000000) (2687096387/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-9671887/1000000000) (9671887/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2376363683/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-91930443/400000000) := imul_px (-2376363683/10000000000) (-91930443/400000000) hp11 hc11 (by norm_num)
  have hi11 : (724421011/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (382613309/2500000000) := imul_nn (724421011/5000000000) (382613309/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (4649890149/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2704363419/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4137768601/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33828248613/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1267670353/5000000000) (-107165437/500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (17688960769/5000000000) (4558885067/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-26140000513/10000000000) (-1011234873/400000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6702580319/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (9046899971/10000000000) := iadd (6702580319/10000000000) (9046899971/10000000000) (iadd (1026330651/312500000) (8581942949/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (310598131/625000000) (5831283623/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-7928495769/5000000000) (-3814505429/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (7968631121/5000000000) (4208746399/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (424075777/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5751012919/10000000000) := isub (424075777/1250000000) (5751012919/10000000000) (isub (5056897953/2500000000) (21688275161/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6702580319/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (424075777/1250000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (17/32) (69/128) (69/64) (4693321/16777216) (6702580319/10000000000) (424075777/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (502015811/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (158705769/312500000) := imul_nn (502015811/1000000000) (158705769/312500000) hp2 hc2 (by norm_num)
  have hi2 : (4619554529/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (292405301/625000000) := imul_nn (4619554529/10000000000) (292405301/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1502015811/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (471205769/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4619554529/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (292405301/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp32 rp33 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (413267877/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2137781649/10000000000) := imul_nn (413267877/2000000000) (2137781649/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5057552159/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2561676537/5000000000) := imul_nn (5057552159/10000000000) (2561676537/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3417299499/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17216366257/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (18900599/19531250) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (980183789/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (44372557/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8438281/200000000) := imul_nn (44372557/1250000000) (8438281/200000000) hp4 hc4 (by norm_num)
  have hi4 : (4666791909/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2361466757/5000000000) := imul_nn (4666791909/10000000000) (2361466757/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17441477951/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17638280307/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14343898597/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3631192851/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp36 rp37 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-687249887/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-154018981/2500000000) := imul_px (-687249887/10000000000) (-154018981/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2045627347/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4153159197/10000000000) := imul_nn (2045627347/5000000000) (4153159197/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (523569627/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17022204383/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18435153291/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18677930601/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp38 rp39 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1344349221/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-63321329/500000000) := imul_px (-1344349221/10000000000) (-63321329/500000000) hp6 hc6 (by norm_num)
  have hi6 : (35117347/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3583450159/10000000000) := imul_nn (35117347/100000000) (3583450159/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15409878843/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15755777803/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21946887991/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (556534519/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1099979/524288) := imul_nn (1090357/524288) (1099979/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2139/1024) (4811/524288) (by norm_num) hx7
  have hc7 : (-5031771809/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-974424221/2000000000) := cos_encl2 _ (2139/1024) (isub (-5031771809/10000000000) (-974424221/2000000000) (imul_py (-4952050703/10000000000) (-4951842211/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39860553/5000000000) (39860553/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1080244263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (873320243/1000000000) := sin_encl2 _ (2139/1024) (iadd (1080244263/1250000000) (873320243/1000000000) (imul_nn (8687395381/10000000000) (8687761153/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-45441277/10000000000) (45441277/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-440656759/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-336190091/2000000000) := imul_px (-440656759/2500000000) (-336190091/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (372699497/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3059236249/10000000000) := imul_nn (372699497/1250000000) (3059236249/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13647251807/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3518706837/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24928483967/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25320617009/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp42 rp43 h1 h2
  have hx8 : (2329903/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2350801/1048576) := imul_nn (2329903/1048576) (2350801/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4571/2048) (10449/1048576) (by norm_num) hx8
  have hc8 : (-1243760323/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6061191273/10000000000) := cos_encl2 _ (4571/2048) (isub (-1243760323/2000000000) (-6061191273/10000000000) (imul_py (-3070074437/5000000000) (-3069922007/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-78652741/10000000000) (78652741/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (978920789/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7954130667/10000000000) := sin_encl2 _ (4571/2048) (iadd (978920789/1250000000) (7954130667/10000000000) (imul_nn (3946276273/5000000000) (7892944433/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30593117/5000000000) (30593117/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2027145691/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-194392911/1000000000) := imul_px (-2027145691/10000000000) (-194392911/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2511654931/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (64820293/250000000) := imul_nn (2511654931/10000000000) (64820293/250000000) hp8 hs8 (by norm_num)
  have hS8 : (2905026529/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6065449119/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13720069449/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27913428729/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp44 rp45 h1 h2
  have hx9 : (1230983/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1241977/524288) := imul_nn (1230983/524288) (1241977/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2415/1024) (5497/524288) (by norm_num) hx9
  have hc9 : (-895076163/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1753067739/2500000000) := cos_encl2 _ (2415/1024) (isub (-895076163/1250000000) (-1753067739/2500000000) (imul_py (-7086634887/10000000000) (-7086245373/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-73974417/10000000000) (73974417/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6980777381/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (17824419/25000000) := sin_encl2 _ (2415/1024) (iadd (6980777381/10000000000) (17824419/25000000) (imul_nn (705507859/1000000000) (7055466391/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-74301209/10000000000) (74301209/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1095276787/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-263582833/1250000000) := imul_px (-1095276787/5000000000) (-263582833/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2099192219/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1090559283/5000000000) := imul_nn (2099192219/10000000000) (1090559283/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4714776271/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5011117787/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29539331117/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6018909459/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-461962421/1000000000) (-854553199/2000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31570160131/10000000000) (32445683803/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-9857491083/5000000000) (-2372245497/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1447110751/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1149369229/1250000000) := iadd (1447110751/2000000000) (1149369229/1250000000) (iadd (26950535921/10000000000) (1760807363/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10077834279/10000000000) (10805222729/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-6935852697/5000000000) (-3346252353/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (18892729971/10000000000) (9815033547/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3832776597/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (723024769/1250000000) := isub (3832776597/10000000000) (723024769/1250000000) (isub (23462843691/10000000000) (24676928123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1447110751/2000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3832776597/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (69/128) (35/64) (69/64) (5132439/16777216) (1447110751/2000000000) (3832776597/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (783473/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (783473/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1537/2048) (3471/1048576) (by norm_num) hx2
  have hc2 : (3645471989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3668067479/5000000000) := cos_encl2 _ (1537/2048) (isub (3645471989/5000000000) (3668067479/5000000000) (imul_nn (7313519433/10000000000) (7313559503/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-4515091/2000000000) (4515091/2000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6795712751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844168859/10000000000) := sin_encl2 _ (1537/2048) (iadd (6795712751/10000000000) (6844168859/10000000000) (imul_nn (3409961061/5000000000) (106561867/156250000) pt46.2 hd2.1 (by norm_num)) (imul_px (-24209371/10000000000) (24209371/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5017757561/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2538137961/5000000000) := imul_nn (5017757561/10000000000) (2538137961/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2338465303/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1183964369/2500000000) := imul_nn (2338465303/5000000000) (1183964369/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15017757561/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7538137961/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2338465303/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1183964369/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241687/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252777/1048576) := imul_nn (1241687/1048576) (1252777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (609/512) (5545/1048576) (by norm_num) hx3
  have hc3 : (3672540599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3770757733/10000000000) := cos_encl2 _ (609/512) (isub (3672540599/10000000000) (3770757733/10000000000) (imul_nn (3721623147/10000000000) (744335037/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-12270637/2500000000) (12270637/2500000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (926184531/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9301336451/10000000000) := sin_encl2 _ (609/512) (iadd (926184531/1000000000) (9301336451/10000000000) (imul_nn (9281525991/10000000000) (928165577/1000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-19680681/10000000000) (19680681/10000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1015636487/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1051787713/5000000000) := imul_nn (1015636487/5000000000) (1051787713/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5122703361/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (64861177/125000000) := imul_nn (5122703361/10000000000) (64861177/125000000) hp3 hs3 (by norm_num)
  have hS3 : (3409806107/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4294962837/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9799633967/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2481187909/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1566947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1566947/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1537/1024) (6941/1048576) (by norm_num) hx4
  have hc4 : (25263279/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (763663777/10000000000) := cos_encl2 _ (1537/1024) (isub (25263279/400000000) (763663777/10000000000) (imul_nn (697615233/10000000000) (697630519/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-33016629/5000000000) (33016629/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1246349927/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495063459/2500000000) := sin_encl2 _ (1537/1024) (iadd (1246349927/1250000000) (2495063459/2500000000) (imul_nn (9975417349/10000000000) (9975635903/10000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-4617933/10000000000) (4617933/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (299144911/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (182821791/5000000000) := imul_nn (299144911/10000000000) (182821791/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1180651929/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4778563371/10000000000) := imul_nn (1180651929/2500000000) (4778563371/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8674087723/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1754549493/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14522241683/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14703315007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1819371/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835285/1048576) := imul_nn (1819371/1048576) (1835285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3569/2048) (7957/1048576) (by norm_num) hx5
  have hc5 : (-178510983/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1635529143/10000000000) := cos_encl2 _ (3569/2048) (isub (-178510983/1000000000) (-1635529143/10000000000) (imul_py (-1710344109/10000000000) (-106893429/625000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-74765721/10000000000) (74765721/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9839388129/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77075229/78125000) := sin_encl2 _ (3569/2048) (iadd (9839388129/10000000000) (77075229/78125000) (imul_nn (4926183441/5000000000) (9852650559/10000000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-12978753/10000000000) (12978753/10000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-759166889/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-85857777/1250000000) := imul_px (-759166889/10000000000) (-85857777/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (413218191/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4195629301/10000000000) := imul_nn (413218191/1000000000) (4195629301/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16589008557/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8429316357/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18654423593/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4724736077/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2025161/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2025161/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3973/2048) (9015/1048576) (by norm_num) hx6
  have hc6 : (-3688364561/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-881966693/2500000000) := cos_encl2 _ (3973/2048) (isub (-3688364561/10000000000) (-881966693/2500000000) (imul_py (-1804091171/5000000000) (-3608048991/10000000000) pt50.1 hd6.1 (by norm_num)) (imul_px (-80182219/10000000000) (80182219/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9357382467/10000000000) := sin_encl2 _ (3973/2048) (iadd (9294996001/10000000000) (9357382467/10000000000) (imul_nn (4663008447/5000000000) (4663180787/5000000000) pt50.2 hd6.1 (by norm_num)) (imul_nx (-31020893/10000000000) (31020893/10000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-355943593/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1342888107/10000000000) := imul_px (-355943593/2500000000) (-1342888107/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (884538759/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (903029047/2500000000) := imul_nn (884538759/2500000000) (903029047/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3033046837/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15515744607/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22192578629/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1406941281/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2199587/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2218973/1048576) := imul_nn (2199587/1048576) (2218973/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4315/2048) (9693/1048576) (by norm_num) hx7
  have hc7 : (-5187659929/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-628562889/1250000000) := cos_encl2 _ (4315/2048) (isub (-5187659929/10000000000) (-628562889/1250000000) (imul_py (-2554095323/5000000000) (-1021594479/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-79469283/10000000000) (79469283/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4274647617/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1728820483/2000000000) := sin_encl2 _ (4315/2048) (iadd (4274647617/5000000000) (1728820483/2000000000) (imul_nn (8596515171/10000000000) (4298441239/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-47219937/10000000000) (47219937/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-922535999/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-880740257/5000000000) := imul_px (-922535999/5000000000) (-880740257/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1497405553/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1537204783/5000000000) := imul_nn (1497405553/5000000000) (1537204783/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13320162187/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13754264093/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5037477947/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12792735031/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2350421/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2350421/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4611/2048) (10411/1048576) (by norm_num) hx8
  have hc8 : (-398143011/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6215655719/10000000000) := cos_encl2 _ (4611/2048) (isub (-398143011/625000000) (-6215655719/10000000000) (imul_py (-6293127041/10000000000) (-3146408427/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_px (-15432227/2000000000) (15432227/2000000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3854328107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1566800891/2000000000) := sin_encl2 _ (4611/2048) (iadd (3854328107/5000000000) (1566800891/2000000000) (imul_nn (3885569403/5000000000) (7771521863/10000000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-1952581/312500000) (1952581/312500000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-422107167/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2026118369/10000000000) := imul_px (-422107167/2000000000) (-2026118369/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1256395999/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1297739339/5000000000) := imul_nn (1256395999/5000000000) (1297739339/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (700601647/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2932036431/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27700181733/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1409047437/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2483953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2505999/1048576) := imul_nn (2483953/1048576) (2505999/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4873/2048) (11023/1048576) (by norm_num) hx9
  have hc9 : (-7305788437/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160210439/10000000000) := cos_encl2 _ (4873/2048) (isub (-7305788437/10000000000) (-7160210439/10000000000) (imul_py (-7233199273/10000000000) (-7232799603/10000000000) pt53.1 hd9.1 (by norm_num)) (imul_px (-18147291/2500000000) (18147291/2500000000) pt53.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3414355549/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1396233703/2000000000) := sin_encl2 _ (4873/2048) (iadd (3414355549/5000000000) (1396233703/2000000000) (imul_nn (1380949807/2000000000) (3452565289/5000000000) pt53.2 hd9.1 (by norm_num)) (imul_nx (-76037937/10000000000) (76037937/10000000000) pt53.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2273662119/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2190429419/10000000000) := imul_px (-2273662119/10000000000) (-2190429419/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1044509083/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1086317961/5000000000) := imul_nn (1044509083/5000000000) (1086317961/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8935964233/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1907543261/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29789199899/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15176792331/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2602845/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2625699/1048576) := imul_nn (2602845/1048576) (2625699/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2553/1024) (11427/1048576) (by norm_num) hx10
  have hc10 : (-8036152713/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-316162009/400000000) := cos_encl2 _ (2553/1024) (isub (-8036152713/10000000000) (-316162009/400000000) (imul_py (-3985169053/5000000000) (-62264569/78125000) pt54.1 hd10.1 (by norm_num)) (imul_px (-65814607/10000000000) (65814607/10000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5952130399/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3063102353/5000000000) := sin_encl2 _ (2553/1024) (iadd (5952130399/10000000000) (3063102353/5000000000) (imul_nn (3019494123/5000000000) (6039346859/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_nx (-86857847/10000000000) (86857847/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1182410741/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1142239039/5000000000) := imul_px (-1182410741/5000000000) (-1142239039/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (172032199/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (901387829/5000000000) := imul_nn (172032199/1000000000) (901387829/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6571142751/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7253238227/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31509521889/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50244313/15625000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2710811/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2734821/1048576) := imul_nn (2710811/1048576) (2734821/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2659/1024) (12005/1048576) (by norm_num) hx11
  have hc11 : (-8611068517/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8491819167/10000000000) := cos_encl2 _ (2659/1024) (isub (-8611068517/10000000000) (-8491819167/10000000000) (imul_py (-342068963/400000000) (-8551163609/10000000000) pt55.1 hd11.1 (by norm_num)) (imul_px (-29672221/5000000000) (29672221/5000000000) pt55.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2542594713/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5281344129/10000000000) := sin_encl2 _ (2659/1024) (iadd (2542594713/5000000000) (5281344129/10000000000) (imul_nn (129577423/250000000) (1036687327/2000000000) pt55.2 hd11.1 (by norm_num)) (imul_nx (-48953747/5000000000) (48953747/5000000000) pt55.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-602223109/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1165721397/5000000000) := imul_px (-602223109/2500000000) (-1165721397/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (279229409/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (23084733/156250000) := imul_nn (279229409/2000000000) (23084733/156250000) hp11 hs11 (by norm_num)
  have hS11 : (832450063/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4921795433/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16452834467/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (525527863/156250000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp57 rp58 h1 h2
  have hx12 : (2809177/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2834087/1048576) := imul_nn (2809177/1048576) (2834087/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5511/2048) (12455/1048576) (by norm_num) hx12
  have hc12 : (-9053271743/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8949161911/10000000000) := cos_encl2 _ (5511/2048) (isub (-9053271743/10000000000) (-8949161911/10000000000) (imul_py (-1125191791/1250000000) (-4500449663/5000000000) pt56.1 hd12.1 (by norm_num)) (imul_px (-10347483/2000000000) (10347483/2000000000) pt56.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4248501913/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4462649879/10000000000) := sin_encl2 _ (5511/2048) (iadd (4248501913/10000000000) (4462649879/10000000000) (imul_nn (4355422261/10000000000) (4355729531/10000000000) pt56.2 hd12.1 (by norm_num)) (imul_nx (-26730087/2500000000) (26730087/2500000000) pt56.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1209095903/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2344423/10000000) := imul_px (-1209095903/5000000000) (-2344423/10000000) hp12 hc12 (by norm_num)
  have hi12 : (556492647/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (745003/6250000) := imul_nn (556492647/5000000000) (745003/6250000) hp12 hs12 (by norm_num)
  have hS12 : (1744058509/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2577372433/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8504663557/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (272076469/78125000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp60 rp61 h1 h2
  have hx13 : (181227/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (182805/65536) := imul_nn (181227/65536) (182805/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (711/256) (789/65536) (by norm_num) hx13
  have hc13 : (-4693402657/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4650174771/5000000000) := cos_encl2 _ (711/256) (isub (-4693402657/5000000000) (-4650174771/5000000000) (imul_py (-934391601/1000000000) (-4671619423/5000000000) pt59.1 hd13.1 (by norm_num)) (imul_px (-5361163/1250000000) (5361163/1250000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3449724461/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3674968899/10000000000) := sin_encl2 _ (711/256) (iadd (3449724461/10000000000) (3674968899/10000000000) (imul_nn (3562217591/10000000000) (3562475769/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-11249313/1000000000) (11249313/1000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-96116001/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-145845801/625000000) := imul_px (-96116001/400000000) (-145845801/625000000) hp13 hc13 (by norm_num)
  have hi13 : (865563729/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (470372111/5000000000) := imul_nn (865563729/10000000000) (470372111/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-164710379/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (243839617/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34884217957/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17883266127/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-114299821/10000000000) (308831961/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9402386871/2500000000) (38896103827/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1249508013/400000000) (-1895995413/625000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3128773669/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (443450459/500000000) := iadd (3128773669/5000000000) (443450459/500000000) (iadd (37495247663/10000000000) (9801233947/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-716490149/10000000000) (8286737/312500000) hT hS13 (by norm_num)
  have f2 := imul_py (-3353112399/2000000000) (-8039722107/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (11252328477/10000000000) (6114837443/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3133279179/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2889204551/5000000000) := isub (3133279179/10000000000) (2889204551/5000000000) (isub (3072590813/2000000000) (17030737579/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3128773669/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3133279179/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (17/32) (69/128) (87/80) (4294749/16777216) (3128773669/5000000000) (3133279179/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (783473/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (783473/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1537/2048) (3471/1048576) (by norm_num) hx2
  have hc2 : (3645471989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3668067479/5000000000) := cos_encl2 _ (1537/2048) (isub (3645471989/5000000000) (3668067479/5000000000) (imul_nn (7313519433/10000000000) (7313559503/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-4515091/2000000000) (4515091/2000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6795712751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844168859/10000000000) := sin_encl2 _ (1537/2048) (iadd (6795712751/10000000000) (6844168859/10000000000) (imul_nn (3409961061/5000000000) (106561867/156250000) pt46.2 hd2.1 (by norm_num)) (imul_px (-24209371/10000000000) (24209371/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2495329411/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2524430493/5000000000) := imul_nn (2495329411/5000000000) (2524430493/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2325836263/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4710281003/10000000000) := imul_nn (2325836263/5000000000) (4710281003/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7495329411/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7524430493/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2325836263/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4710281003/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp32 rp33 h1 h2
  have hx3 : (1241687/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252777/1048576) := imul_nn (1241687/1048576) (1252777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (609/512) (5545/1048576) (by norm_num) hx3
  have hc3 : (3672540599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3770757733/10000000000) := cos_encl2 _ (609/512) (isub (3672540599/10000000000) (3770757733/10000000000) (imul_nn (3721623147/10000000000) (744335037/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-12270637/2500000000) (12270637/2500000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (926184531/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9301336451/10000000000) := sin_encl2 _ (609/512) (iadd (926184531/1000000000) (9301336451/10000000000) (imul_nn (9281525991/10000000000) (928165577/1000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-19680681/10000000000) (19680681/10000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2013913509/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2085597749/10000000000) := imul_nn (2013913509/10000000000) (2085597749/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5078924219/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1028909717/2000000000) := imul_nn (5078924219/10000000000) (1028909717/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17004572331/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3426891747/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1946119349/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2463707397/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4 : (1566947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1566947/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1537/1024) (6941/1048576) (by norm_num) hx4
  have hc4 : (25263279/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (763663777/10000000000) := cos_encl2 _ (1537/1024) (isub (25263279/400000000) (763663777/10000000000) (imul_nn (697615233/10000000000) (697630519/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-33016629/5000000000) (33016629/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1246349927/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495063459/2500000000) := sin_encl2 _ (1537/1024) (iadd (1246349927/1250000000) (2495063459/2500000000) (imul_nn (9975417349/10000000000) (9975635903/10000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-4617933/10000000000) (4617933/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (147961259/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (361704871/10000000000) := imul_nn (147961259/5000000000) (361704871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4671735721/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (59088609/125000000) := imul_nn (4671735721/10000000000) (59088609/125000000) hp4 hs4 (by norm_num)
  have hS4 : (17300494849/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8748081803/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7201166233/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3645479577/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp36 rp37 h1 h2
  have hx5 : (1819371/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835285/1048576) := imul_nn (1819371/1048576) (1835285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3569/2048) (7957/1048576) (by norm_num) hx5
  have hc5 : (-178510983/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1635529143/10000000000) := cos_encl2 _ (3569/2048) (isub (-178510983/1000000000) (-1635529143/10000000000) (imul_py (-1710344109/10000000000) (-106893429/625000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-74765721/10000000000) (74765721/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9839388129/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77075229/78125000) := sin_encl2 _ (3569/2048) (iadd (9839388129/10000000000) (77075229/78125000) (imul_nn (4926183441/5000000000) (9852650559/10000000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-12978753/10000000000) (12978753/10000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-187420287/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-33913991/500000000) := imul_px (-187420287/2500000000) (-33913991/500000000) hp5 hc5 (by norm_num)
  have hi5 : (204027499/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (828641037/2000000000) := imul_nn (204027499/500000000) (828641037/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (16550813701/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8408941893/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9241441223/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18725123493/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp38 rp39 h1 h2
  have hx6 : (2025161/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2025161/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3973/2048) (9015/1048576) (by norm_num) hx6
  have hc6 : (-3688364561/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-881966693/2500000000) := cos_encl2 _ (3973/2048) (isub (-3688364561/10000000000) (-881966693/2500000000) (imul_py (-1804091171/5000000000) (-3608048991/10000000000) pt50.1 hd6.1 (by norm_num)) (imul_px (-80182219/10000000000) (80182219/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9357382467/10000000000) := sin_encl2 _ (3973/2048) (iadd (9294996001/10000000000) (9357382467/10000000000) (imul_nn (4663008447/5000000000) (4663180787/5000000000) pt50.2 hd6.1 (by norm_num)) (imul_nx (-31020893/10000000000) (31020893/10000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-701991473/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-264844233/2000000000) := imul_px (-701991473/5000000000) (-264844233/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3488972581/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1780952667/5000000000) := imul_nn (3488972581/10000000000) (1780952667/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3029366151/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15493662621/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21971855027/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22287028827/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7 : (2199587/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2218973/1048576) := imul_nn (2199587/1048576) (2218973/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4315/2048) (9693/1048576) (by norm_num) hx7
  have hc7 : (-5187659929/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-628562889/1250000000) := cos_encl2 _ (4315/2048) (isub (-5187659929/10000000000) (-628562889/1250000000) (imul_py (-2554095323/5000000000) (-1021594479/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-79469283/10000000000) (79469283/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4274647617/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1728820483/2000000000) := sin_encl2 _ (4315/2048) (iadd (4274647617/5000000000) (1728820483/2000000000) (imul_nn (8596515171/10000000000) (4298441239/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-47219937/10000000000) (47219937/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1817234563/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1734904451/10000000000) := imul_px (-1817234563/10000000000) (-1734904451/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (18435171/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3028024561/10000000000) := imul_nn (18435171/62500000) (3028024561/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (416549881/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1375875817/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24921482387/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6328763347/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp42 rp43 h1 h2
  have hx8 : (2350421/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2350421/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4611/2048) (10411/1048576) (by norm_num) hx8
  have hc8 : (-398143011/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6215655719/10000000000) := cos_encl2 _ (4611/2048) (isub (-398143011/625000000) (-6215655719/10000000000) (imul_py (-6293127041/10000000000) (-3146408427/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_px (-15432227/2000000000) (15432227/2000000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3854328107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1566800891/2000000000) := sin_encl2 _ (4611/2048) (iadd (3854328107/5000000000) (1566800891/2000000000) (imul_nn (3885569403/5000000000) (7771521863/10000000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-1952581/312500000) (1952581/312500000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2076525837/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-398693707/2000000000) := imul_px (-2076525837/10000000000) (-398693707/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (98891987/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1276827061/5000000000) := imul_nn (98891987/400000000) (1276827061/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2250614071/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2353057927/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13696891031/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2786870751/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp44 rp45 h1 h2
  have hx9 : (2483953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2505999/1048576) := imul_nn (2483953/1048576) (2505999/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4873/2048) (11023/1048576) (by norm_num) hx9
  have hc9 : (-7305788437/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7160210439/10000000000) := cos_encl2 _ (4873/2048) (isub (-7305788437/10000000000) (-7160210439/10000000000) (imul_py (-7233199273/10000000000) (-7232799603/10000000000) pt53.1 hd9.1 (by norm_num)) (imul_px (-18147291/2500000000) (18147291/2500000000) pt53.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3414355549/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1396233703/2000000000) := sin_encl2 _ (4873/2048) (iadd (3414355549/5000000000) (1396233703/2000000000) (imul_nn (1380949807/2000000000) (3452565289/5000000000) pt53.2 hd9.1 (by norm_num)) (imul_nx (-76037937/10000000000) (76037937/10000000000) pt53.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-69842699/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1076574801/5000000000) := imul_px (-69842699/312500000) (-1076574801/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2053464309/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2135659549/10000000000) := imul_nn (2053464309/10000000000) (2135659549/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9018103987/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9612140033/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29447246371/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30004367059/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-4430595797/10000000000) (-4086328369/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31747812493/10000000000) (32629749177/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-628584291/312500000) (-9689173209/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (900314923/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (916507439/1000000000) := iadd (900314923/1250000000) (916507439/1000000000) (iadd (3414652087/1250000000) (3567927601/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (60766521/62500000) (5226601143/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-6915068971/5000000000) (-13343283511/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (18481178781/10000000000) (19220935941/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (384499093/1000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5802161447/10000000000) := isub (384499093/1000000000) (5802161447/10000000000) (isub (23065926871/10000000000) (6070835057/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (900314923/1250000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (384499093/1000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (69/128) (35/64) (87/80) (5132439/16777216) (900314923/1250000000) (384499093/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (499304651/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (252557869/500000000) := imul_nn (499304651/1000000000) (252557869/500000000) hp2 hc2 (by norm_num)
  have hi2 : (574325801/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2326609177/5000000000) := imul_nn (574325801/1250000000) (2326609177/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1499304651/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (752557869/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (574325801/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2326609177/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (81947203/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (52987799/250000000) := imul_nn (81947203/400000000) (52987799/250000000) hp3 hc3 (by norm_num)
  have hi3 : (1253582351/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1269892101/2500000000) := imul_nn (1253582351/2500000000) (1269892101/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3408345317/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (858533467/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2402233953/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4866393379/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (87789161/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (417369189/10000000000) := imul_nn (87789161/2500000000) (417369189/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (288532607/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4672058041/10000000000) := imul_nn (288532607/625000000) (4672058041/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17392883229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17588038529/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3556364381/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14404844799/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-678662653/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-608378093/10000000000) := imul_px (-678662653/10000000000) (-608378093/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1010033679/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (410126519/1000000000) := imul_nn (1010033679/2500000000) (410126519/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (522319393/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4244915109/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (228319903/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18506109989/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-41426937/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1248822499/10000000000) := imul_px (-41426937/312500000) (-1248822499/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (216432469/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3533638113/10000000000) := imul_nn (216432469/625000000) (3533638113/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (60111557/39062500) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15730837937/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (84876999/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11019874051/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1099979/524288) := imul_nn (1090357/524288) (1099979/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2139/1024) (4811/524288) (by norm_num) hx7
  have hc7 : (-5031771809/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-974424221/2000000000) := cos_encl2 _ (2139/1024) (isub (-5031771809/10000000000) (-974424221/2000000000) (imul_py (-4952050703/10000000000) (-4951842211/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39860553/5000000000) (39860553/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1080244263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (873320243/1000000000) := sin_encl2 _ (2139/1024) (iadd (1080244263/1250000000) (873320243/1000000000) (imul_nn (8687395381/10000000000) (8687761153/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-45441277/10000000000) (45441277/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1736033699/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-33111783/200000000) := imul_px (-1736033699/10000000000) (-33111783/200000000) hp7 hc7 (by norm_num)
  have hi7 : (293661121/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3013080539/10000000000) := imul_nn (293661121/1000000000) (3013080539/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13652524893/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14075248787/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12332561477/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25052828641/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-6377847107/10000000000) (-6079639991/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (26360850157/10000000000) (27010080879/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-12152235893/10000000000) (-231782481/200000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7830767157/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4670658419/5000000000) := iadd (7830767157/10000000000) (4670658419/5000000000) (iadd (399660061/200000000) (2616305111/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14591135979/10000000000) (15174877599/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5676031489/5000000000) (-2196737513/2000000000) hM hI7 (by norm_num)
  have f3 := icmul (2055627847/1000000000) (21091563773/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4483259771/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5970662107/10000000000) := isub (4483259771/10000000000) (5970662107/10000000000) (isub (3196852943/1250000000) (26526940577/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7830767157/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4483259771/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (35/64) (71/128) (69/64) (5788381/16777216) (7830767157/10000000000) (4483259771/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp74 rp75 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1241520229/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (251193919/500000000) := imul_nn (1241520229/2500000000) (251193919/500000000) hp2 hc2 (by norm_num)
  have hi2 : (2284896321/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4628088441/10000000000) := imul_nn (2284896321/5000000000) (4628088441/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3741520229/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (751193919/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2284896321/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4628088441/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (406234339/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1050699119/5000000000) := imul_nn (406234339/2000000000) (1050699119/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (994295213/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5036157517/10000000000) := imul_nn (994295213/2000000000) (5036157517/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16997252611/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8562638309/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9541268707/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4832122979/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (34737397/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (82574667/2000000000) := imul_nn (34737397/1000000000) (82574667/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2283396177/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (92434623/200000000) := imul_nn (2283396177/5000000000) (92434623/200000000) hp4 hs4 (by norm_num)
  have hS4 : (17344626581/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17538149953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14108061061/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3571494277/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp80 rp81 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-67018281/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-600776333/10000000000) := imul_px (-67018281/1000000000) (-600776333/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (398965273/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (506252521/1250000000) := imul_nn (398965273/1000000000) (506252521/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (16674443771/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (846868681/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18097713791/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4583999319/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-130723451/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1231463157/10000000000) := imul_px (-130723451/1000000000) (-1231463157/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (853695739/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1742259243/5000000000) := imul_nn (853695739/2500000000) (1742259243/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15367209261/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15705910463/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21512496747/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10910257881/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-3497019127/5000000000) (-6723154051/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (11495740449/5000000000) (5881310889/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-392170353/500000000) (-3694389471/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (63703403/78125000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9413310563/10000000000) := iadd (63703403/78125000) (9413310563/10000000000) (iadd (3999360661/2500000000) (3360417901/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16423704897/10000000000) (8466467359/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4858474213/5000000000) (-4705858663/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2561087217/1250000000) (5226777729/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4928311307/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (48134261/78125000) := isub (4928311307/10000000000) (48134261/78125000) (isub (25835422223/10000000000) (3331235393/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (63703403/78125000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4928311307/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (71/128) (9/16) (69/64) (6209967/16777216) (63703403/78125000) (4928311307/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (783473/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (783473/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1537/2048) (3471/1048576) (by norm_num) hx2
  have hc2 : (3645471989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3668067479/5000000000) := cos_encl2 _ (1537/2048) (isub (3645471989/5000000000) (3668067479/5000000000) (imul_nn (7313519433/10000000000) (7313559503/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-4515091/2000000000) (4515091/2000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6795712751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844168859/10000000000) := sin_encl2 _ (1537/2048) (iadd (6795712751/10000000000) (6844168859/10000000000) (imul_nn (3409961061/5000000000) (106561867/156250000) pt46.2 hd2.1 (by norm_num)) (imul_px (-24209371/10000000000) (24209371/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (992741307/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2510797141/5000000000) := imul_nn (992741307/2000000000) (2510797141/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (92531019/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (585605353/1250000000) := imul_nn (92531019/200000000) (585605353/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2992741307/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7510797141/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (92531019/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (585605353/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (1241687/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252777/1048576) := imul_nn (1241687/1048576) (1252777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (609/512) (5545/1048576) (by norm_num) hx3
  have hc3 : (3672540599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3770757733/10000000000) := cos_encl2 _ (609/512) (isub (3672540599/10000000000) (3770757733/10000000000) (imul_nn (3721623147/10000000000) (744335037/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-12270637/2500000000) (12270637/2500000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (926184531/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9301336451/10000000000) := sin_encl2 _ (609/512) (iadd (926184531/1000000000) (9301336451/10000000000) (imul_nn (9281525991/10000000000) (928165577/1000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-19680681/10000000000) (19680681/10000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (12479389/62500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2067774029/10000000000) := imul_nn (12479389/62500000) (2067774029/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2517759407/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (204023311/400000000) := imul_nn (2517759407/5000000000) (204023311/400000000) hp3 hs3 (by norm_num)
  have hS3 : (678416351/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17089368311/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2415517441/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9785425599/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (1566947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1566947/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1537/1024) (6941/1048576) (by norm_num) hx4
  have hc4 : (25263279/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (763663777/10000000000) := cos_encl2 _ (1537/1024) (isub (25263279/400000000) (763663777/10000000000) (imul_nn (697615233/10000000000) (697630519/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-33016629/5000000000) (33016629/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1246349927/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495063459/2500000000) := sin_encl2 _ (1537/1024) (iadd (1246349927/1250000000) (2495063459/2500000000) (imul_nn (9975417349/10000000000) (9975635903/10000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-4617933/10000000000) (4617933/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (292734871/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (44726073/1250000000) := imul_nn (292734871/10000000000) (44726073/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4621412269/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2338084243/5000000000) := imul_nn (4621412269/10000000000) (2338084243/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8626571823/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3489435379/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14283482033/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2892318817/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (1819371/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835285/1048576) := imul_nn (1819371/1048576) (1835285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3569/2048) (7957/1048576) (by norm_num) hx5
  have hc5 : (-178510983/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1635529143/10000000000) := cos_encl2 _ (3569/2048) (isub (-178510983/1000000000) (-1635529143/10000000000) (imul_py (-1710344109/10000000000) (-106893429/625000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-74765721/10000000000) (74765721/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9839388129/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77075229/78125000) := sin_encl2 _ (3569/2048) (iadd (9839388129/10000000000) (77075229/78125000) (imul_nn (4926183441/5000000000) (9852650559/10000000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-12978753/10000000000) (12978753/10000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-740313831/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-133960951/2000000000) := imul_px (-740313831/10000000000) (-133960951/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1007390939/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (818287111/2000000000) := imul_nn (1007390939/2500000000) (818287111/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3302565963/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (838868607/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18313045789/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (463825741/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (2025161/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2025161/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3973/2048) (9015/1048576) (by norm_num) hx6
  have hc6 : (-3688364561/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-881966693/2500000000) := cos_encl2 _ (3973/2048) (isub (-3688364561/10000000000) (-881966693/2500000000) (imul_py (-1804091171/5000000000) (-3608048991/10000000000) pt50.1 hd6.1 (by norm_num)) (imul_px (-80182219/10000000000) (80182219/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9357382467/10000000000) := sin_encl2 _ (3973/2048) (iadd (9294996001/10000000000) (9357382467/10000000000) (imul_nn (4663008447/5000000000) (4663180787/5000000000) pt50.2 hd6.1 (by norm_num)) (imul_nx (-31020893/10000000000) (31020893/10000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-276893353/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-261162741/2000000000) := imul_px (-276893353/2000000000) (-261162741/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (53757403/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1756196387/5000000000) := imul_nn (53757403/156250000) (1756196387/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (302567261/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3094311687/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21753519581/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11032711207/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (2199587/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2218973/1048576) := imul_nn (2199587/1048576) (2218973/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4315/2048) (9693/1048576) (by norm_num) hx7
  have hc7 : (-5187659929/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-628562889/1250000000) := cos_encl2 _ (4315/2048) (isub (-5187659929/10000000000) (-628562889/1250000000) (imul_py (-2554095323/5000000000) (-1021594479/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-79469283/10000000000) (79469283/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4274647617/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1728820483/2000000000) := sin_encl2 _ (4315/2048) (iadd (4274647617/5000000000) (1728820483/2000000000) (imul_nn (8596515171/10000000000) (4298441239/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-47219937/10000000000) (47219937/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-3495737/19531250) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1708729117/10000000000) := imul_px (-3495737/19531250) (-1708729117/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (72628123/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2982339751/10000000000) := imul_nn (72628123/250000000) (2982339751/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6669272853/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6881414659/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24658644501/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5009552433/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp84 rp85 h1 h2
  have hx8 : (2350421/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2371243/1048576) := imul_nn (2350421/1048576) (2371243/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4611/2048) (10411/1048576) (by norm_num) hx8
  have hc8 : (-398143011/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6215655719/10000000000) := cos_encl2 _ (4611/2048) (isub (-398143011/625000000) (-6215655719/10000000000) (imul_py (-6293127041/10000000000) (-3146408427/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_px (-15432227/2000000000) (15432227/2000000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3854328107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1566800891/2000000000) := sin_encl2 _ (4611/2048) (iadd (3854328107/5000000000) (1566800891/2000000000) (imul_nn (3885569403/5000000000) (7771521863/10000000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-1952581/312500000) (1952581/312500000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-31922871/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1961345157/10000000000) := imul_px (-31922871/156250000) (-1961345157/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2432460261/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (628125841/2500000000) := imul_nn (2432460261/10000000000) (628125841/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5647740981/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11801484161/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13545552381/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27560265529/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-5347547511/10000000000) (-5030019311/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29207597321/10000000000) (29971788763/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-31922871/19531250) (-1961345157/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3757769929/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (2312752049/2500000000) := iadd (3757769929/5000000000) (2312752049/2500000000) (iadd (2386004981/1000000000) (6235442363/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1217794149/1000000000) (6417057013/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-6244122659/5000000000) (-12064007589/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (2432460261/1250000000) (628125841/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4141922167/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (732834657/1250000000) := isub (4141922167/10000000000) (732834657/1250000000) (isub (24241949079/10000000000) (1582647459/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3757769929/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4141922167/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (71/128) (87/80) (5380749/16777216) (3757769929/5000000000) (4141922167/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp74 rp75 h1 h2
  have hx2 : (783473/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (783473/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1537/2048) (3471/1048576) (by norm_num) hx2
  have hc2 : (3645471989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3668067479/5000000000) := cos_encl2 _ (1537/2048) (isub (3645471989/5000000000) (3668067479/5000000000) (imul_nn (7313519433/10000000000) (7313559503/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-4515091/2000000000) (4515091/2000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6795712751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844168859/10000000000) := sin_encl2 _ (1537/2048) (iadd (6795712751/10000000000) (6844168859/10000000000) (imul_nn (3409961061/5000000000) (106561867/156250000) pt46.2 hd2.1 (by norm_num)) (imul_px (-24209371/10000000000) (24209371/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (987379879/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4994474939/10000000000) := imul_nn (987379879/2000000000) (4994474939/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4601564663/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4659542121/10000000000) := imul_nn (4601564663/10000000000) (4659542121/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2987379879/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14994474939/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4601564663/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4659542121/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3 : (1241687/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252777/1048576) := imul_nn (1241687/1048576) (1252777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (609/512) (5545/1048576) (by norm_num) hx3
  have hc3 : (3672540599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3770757733/10000000000) := cos_encl2 _ (609/512) (isub (3672540599/10000000000) (3770757733/10000000000) (imul_nn (3721623147/10000000000) (744335037/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-12270637/2500000000) (12270637/2500000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (926184531/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9301336451/10000000000) := sin_encl2 _ (609/512) (iadd (926184531/1000000000) (9301336451/10000000000) (imul_nn (9281525991/10000000000) (928165577/1000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-19680681/10000000000) (19680681/10000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (247454759/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2050102467/10000000000) := imul_nn (247454759/1250000000) (2050102467/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4992484387/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (632124037/1250000000) := imul_nn (4992484387/10000000000) (632124037/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (16916537467/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8522288703/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (191880981/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9716534417/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4 : (1566947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1566947/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1537/1024) (6941/1048576) (by norm_num) hx4
  have hc4 : (25263279/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (763663777/10000000000) := cos_encl2 _ (1537/1024) (isub (25263279/400000000) (763663777/10000000000) (imul_nn (697615233/10000000000) (697630519/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-33016629/5000000000) (33016629/5000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1246349927/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495063459/2500000000) := sin_encl2 _ (1537/1024) (iadd (1246349927/1250000000) (2495063459/2500000000) (imul_nn (9975417349/10000000000) (9975635903/10000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-4617933/10000000000) (4617933/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3619769/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (35395431/1000000000) := imul_nn (3619769/125000000) (35395431/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4571630231/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2312898659/5000000000) := imul_nn (4571630231/10000000000) (2312898659/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17206118987/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4349632929/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14165679281/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2868466347/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp80 rp81 h1 h2
  have hx5 : (1819371/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835285/1048576) := imul_nn (1819371/1048576) (1835285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3569/2048) (7957/1048576) (by norm_num) hx5
  have hc5 : (-178510983/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1635529143/10000000000) := cos_encl2 _ (3569/2048) (isub (-178510983/1000000000) (-1635529143/10000000000) (imul_py (-1710344109/10000000000) (-106893429/625000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-74765721/10000000000) (74765721/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9839388129/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77075229/78125000) := sin_encl2 _ (3569/2048) (iadd (9839388129/10000000000) (77075229/78125000) (imul_nn (4926183441/5000000000) (9852650559/10000000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-12978753/10000000000) (12978753/10000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-731063661/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-661435461/10000000000) := imul_px (-731063661/10000000000) (-661435461/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (124350433/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4040313353/10000000000) := imul_nn (124350433/312500000) (4040313353/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8237527663/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3347419251/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18144893137/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (574457659/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6 : (2025161/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2025161/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3973/2048) (9015/1048576) (by norm_num) hx6
  have hc6 : (-3688364561/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-881966693/2500000000) := cos_encl2 _ (3973/2048) (isub (-3688364561/10000000000) (-881966693/2500000000) (imul_py (-1804091171/5000000000) (-3608048991/10000000000) pt50.1 hd6.1 (by norm_num)) (imul_px (-80182219/10000000000) (80182219/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9357382467/10000000000) := sin_encl2 _ (3973/2048) (iadd (9294996001/10000000000) (9357382467/10000000000) (imul_nn (4663008447/5000000000) (4663180787/5000000000) pt50.2 hd6.1 (by norm_num)) (imul_nx (-31020893/10000000000) (31020893/10000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1365221871/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1287662153/10000000000) := imul_px (-1365221871/10000000000) (-1287662153/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3392649251/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3463568469/10000000000) := imul_nn (3392649251/10000000000) (3463568469/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3021966691/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7724717051/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5384385597/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21846213557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7 : (2199587/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2218973/1048576) := imul_nn (2199587/1048576) (2218973/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4315/2048) (9693/1048576) (by norm_num) hx7
  have hc7 : (-5187659929/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-628562889/1250000000) := cos_encl2 _ (4315/2048) (isub (-5187659929/10000000000) (-628562889/1250000000) (imul_py (-2554095323/5000000000) (-1021594479/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-79469283/10000000000) (79469283/10000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4274647617/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1728820483/2000000000) := sin_encl2 _ (4315/2048) (iadd (4274647617/5000000000) (1728820483/2000000000) (imul_nn (8596515171/10000000000) (4298441239/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-47219937/10000000000) (47219937/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-55087923/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1682948817/10000000000) := imul_px (-55087923/312500000) (-1682948817/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2861294103/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1468671901/5000000000) := imul_nn (2861294103/10000000000) (1468671901/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13347019919/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2753297057/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24398836491/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24783557359/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-6130387979/10000000000) (-2919660607/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (26304995591/10000000000) (6738029657/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-385615461/312500000) (-11780641719/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (391745643/500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1866431139/2000000000) := iadd (391745643/500000000) (1866431139/2000000000) (iadd (5043651903/2500000000) (10556398707/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (287795117/200000000) (3742763187/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11036427887/10000000000) (-2668622741/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (20029058721/10000000000) (10280703307/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (22514201/50000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2989210957/5000000000) := isub (22514201/50000000) (2989210957/5000000000) (isub (12532123407/5000000000) (5201496127/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (391745643/500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (22514201/50000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (71/128) (9/16) (87/80) (5701049/16777216) (391745643/500000000) (22514201/50000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (171/160) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (69/64) with g2 | g2
    · 
      rcases le_total σ (69/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (69/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (69/64) with g5 | g5
    · 
      rcases le_total σ (71/128) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (71/128) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (171/160) ≤ |s.im| → |s.im| ≤ (87/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c45
end EM

#print axioms EM.RB_T120_c45.zeta_ne_zero_rect
