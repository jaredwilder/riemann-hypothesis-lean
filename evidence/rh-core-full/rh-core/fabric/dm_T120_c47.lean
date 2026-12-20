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

namespace RB_T120_c47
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

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((7236508569/10000000000) ≤ Real.cos (195/256) ∧ Real.cos (195/256) ≤ (723650857/1000000000)) ∧ ((1725415597/2500000000) ≤ Real.sin (195/256) ∧ Real.sin (195/256) ≤ (6901662389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((355339079/1000000000) ≤ Real.cos (2473/2048) ∧ Real.cos (2473/2048) ≤ (3553390791/10000000000)) ∧ ((1869474941/2000000000) ≤ Real.sin (2473/2048) ∧ Real.sin (2473/2048) ≤ (4673687353/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((468533861/10000000000) ≤ Real.cos (3121/2048) ∧ Real.cos (3121/2048) ≤ (234266931/5000000000)) ∧ ((998901777/1000000000) ≤ Real.sin (3121/2048) ∧ Real.sin (3121/2048) ≤ (9989017771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1969506187/10000000000) ≤ Real.cos (3623/2048) ∧ Real.cos (3623/2048) ≤ (-984753093/5000000000)) ∧ ((612758381/625000000) ≤ Real.sin (3623/2048) ∧ Real.sin (3623/2048) ≤ (9804134097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-242770501/625000000) ≤ Real.cos (2017/1024) ∧ Real.cos (2017/1024) ≤ (-776865603/2000000000)) ∧ ((9214770527/10000000000) ≤ Real.sin (2017/1024) ∧ Real.sin (2017/1024) ≤ (287961579/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1076507667/2000000000) ≤ Real.cos (4381/2048) ∧ Real.cos (4381/2048) ≤ (-2691269167/5000000000)) ∧ ((8427827779/10000000000) ≤ Real.sin (4381/2048) ∧ Real.sin (4381/2048) ≤ (421391389/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3277513947/5000000000) ≤ Real.cos (4681/2048) ∧ Real.cos (4681/2048) ≤ (-6555027893/10000000000)) ∧ ((7551927523/10000000000) ≤ Real.sin (4681/2048) ∧ Real.sin (4681/2048) ≤ (1887981881/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3737341389/5000000000) ≤ Real.cos (2473/1024) ∧ Real.cos (2473/1024) ≤ (-7474682777/10000000000)) ∧ ((6642975039/10000000000) ≤ Real.sin (2473/1024) ∧ Real.sin (2473/1024) ≤ (20759297/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8194516747/10000000000) ≤ Real.cos (81/32) ∧ Real.cos (81/32) ≤ (-4097258373/5000000000)) ∧ ((2865741409/5000000000) ≤ Real.sin (81/32) ∧ Real.sin (81/32) ≤ (5731482819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4373813481/5000000000) ≤ Real.cos (2699/1024) ∧ Real.cos (2699/1024) ≤ (-8747626961/10000000000)) ∧ ((2422757857/5000000000) ≤ Real.sin (2699/1024) ∧ Real.sin (2699/1024) ≤ (969103143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4585310407/5000000000) ≤ Real.cos (2797/1024) ∧ Real.cos (2797/1024) ≤ (-9170620813/10000000000)) ∧ ((996861133/2500000000) ≤ Real.sin (2797/1024) ∧ Real.sin (2797/1024) ≤ (3987444533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4742615571/5000000000) ≤ Real.cos (2887/1024) ∧ Real.cos (2887/1024) ≤ (-9485231141/10000000000)) ∧ ((1583539563/5000000000) ≤ Real.sin (2887/1024) ∧ Real.sin (2887/1024) ≤ (3167079127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9711680679/10000000000) ≤ Real.cos (5941/2048) ∧ Real.cos (5941/2048) ≤ (-4855840339/5000000000)) ∧ ((2383958557/10000000000) ≤ Real.sin (5941/2048) ∧ Real.sin (5941/2048) ≤ (1191979279/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4932067011/5000000000) ≤ Real.cos (381/128) ∧ Real.cos (381/128) ≤ (-9864134021/10000000000)) ∧ ((1642820749/10000000000) ≤ Real.sin (381/128) ∧ Real.sin (381/128) ≤ (6571283/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1999252853/2000000000) ≤ Real.cos (3189/1024) ∧ Real.cos (3189/1024) ≤ (-1249533033/1250000000)) ∧ ((273314371/10000000000) ≤ Real.sin (3189/1024) ∧ Real.sin (3189/1024) ≤ (68328593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1998728967/2000000000) ≤ Real.cos (6507/2048) ∧ Real.cos (6507/2048) ≤ (-4996822417/5000000000)) ∧ ((-356458871/10000000000) ≤ Real.sin (6507/2048) ∧ Real.sin (6507/2048) ≤ (-35645887/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4942822503/5000000000) ≤ Real.cos (843/256) ∧ Real.cos (843/256) ≤ (-1977129001/2000000000)) ∧ ((-1507986349/10000000000) ≤ Real.sin (843/256) ∧ Real.sin (843/256) ≤ (-376996587/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((7212876679/10000000000) ≤ Real.cos (1567/2048) ∧ Real.cos (1567/2048) ≤ (180321917/250000000)) ∧ ((1385271237/2000000000) ≤ Real.sin (1567/2048) ∧ Real.sin (1567/2048) ≤ (3463178093/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((3503134151/10000000000) ≤ Real.cos (621/512) ∧ Real.cos (621/512) ≤ (437891769/1250000000)) ∧ ((9366325379/10000000000) ≤ Real.sin (621/512) ∧ Real.sin (621/512) ≤ (468316269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((405117997/10000000000) ≤ Real.cos (1567/1024) ∧ Real.cos (1567/1024) ≤ (202558999/5000000000)) ∧ ((49958953/50000000) ≤ Real.sin (1567/1024) ∧ Real.sin (1567/1024) ≤ (9991790601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-2046040101/10000000000) ≤ Real.cos (3639/2048) ∧ Real.cos (3639/2048) ≤ (-20460401/100000000)) ∧ ((305889009/312500000) ≤ Real.sin (3639/2048) ∧ Real.sin (3639/2048) ≤ (9788448289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-3960683111/10000000000) ≤ Real.cos (4051/2048) ∧ Real.cos (4051/2048) ≤ (-396068311/1000000000)) ∧ ((9182210479/10000000000) ≤ Real.sin (4051/2048) ∧ Real.sin (4051/2048) ≤ (114777631/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-828557931/1250000000) ≤ Real.cos (4701/2048) ∧ Real.cos (4701/2048) ≤ (-6628463447/10000000000)) ∧ ((1497510899/2000000000) ≤ Real.sin (4701/2048) ∧ Real.sin (4701/2048) ≤ (116993039/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-7542405077/10000000000) ≤ Real.cos (4967/2048) ∧ Real.cos (4967/2048) ≤ (-1885601269/2500000000)) ∧ ((6565982459/10000000000) ≤ Real.sin (4967/2048) ∧ Real.sin (4967/2048) ≤ (328299123/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-8255611429/10000000000) ≤ Real.cos (2603/1024) ∧ Real.cos (2603/1024) ≤ (-2063902857/2500000000)) ∧ ((5643126787/10000000000) ≤ Real.sin (2603/1024) ∧ Real.sin (2603/1024) ≤ (1410781697/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-2200372899/2500000000) ≤ Real.cos (5421/2048) ∧ Real.cos (5421/2048) ≤ (-1760298319/2000000000)) ∧ ((949394453/2000000000) ≤ Real.sin (5421/2048) ∧ Real.sin (5421/2048) ≤ (2373486133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-9216717921/10000000000) ≤ Real.cos (2809/1024) ∧ Real.cos (2809/1024) ≤ (-57604487/62500000)) ∧ ((1939852493/5000000000) ≤ Real.sin (2809/1024) ∧ Real.sin (2809/1024) ≤ (3879704987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-238079603/250000000) ≤ Real.cos (5799/2048) ∧ Real.cos (5799/2048) ≤ (-9523184119/10000000000)) ∧ ((1525529763/5000000000) ≤ Real.sin (5799/2048) ∧ Real.sin (5799/2048) ≤ (3051059527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-1948011489/2000000000) ≤ Real.cos (2983/1024) ∧ Real.cos (2983/1024) ≤ (-2435014361/2500000000)) ∧ ((453046619/2000000000) ≤ Real.sin (2983/1024) ∧ Real.sin (2983/1024) ≤ (283154137/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-9884194689/10000000000) ≤ Real.cos (3061/1024) ∧ Real.cos (3061/1024) ≤ (-77220271/78125000)) ∧ ((1517463463/10000000000) ≤ Real.sin (3061/1024) ∧ Real.sin (3061/1024) ≤ (189682933/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-4983587941/5000000000) ≤ Real.cos (1567/512) ∧ Real.cos (1567/512) ≤ (-9967175881/10000000000)) ∧ ((809570839/10000000000) ≤ Real.sin (1567/512) ∧ Real.sin (1567/512) ≤ (20239271/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-1249874841/1250000000) ≤ Real.cos (6405/2048) ∧ Real.cos (6405/2048) ≤ (-9998998727/10000000000)) ∧ ((566031/40000000) ≤ Real.sin (6405/2048) ∧ Real.sin (6405/2048) ≤ (141507751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-9987837533/10000000000) ≤ Real.cos (6535/2048) ∧ Real.cos (6535/2048) ≤ (-2496959383/2500000000)) ∧ ((-493053163/10000000000) ≤ Real.sin (6535/2048) ∧ Real.sin (6535/2048) ≤ (-246526581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-124259591/125000000) ≤ Real.cos (6657/2048) ∧ Real.cos (6657/2048) ≤ (-9940767279/10000000000)) ∧ ((-217361073/2000000000) ≤ Real.sin (6657/2048) ∧ Real.sin (6657/2048) ≤ (-271701341/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-616456333/625000000) ≤ Real.cos (6773/2048) ∧ Real.cos (6773/2048) ≤ (-9863301327/10000000000)) ∧ ((-1647812769/10000000000) ≤ Real.sin (6773/2048) ∧ Real.sin (6773/2048) ≤ (-51494149/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-4880307291/5000000000) ≤ Real.cos (6883/2048) ∧ Real.cos (6883/2048) ≤ (-9760614581/10000000000)) ∧ ((-1087474481/5000000000) ≤ Real.sin (6883/2048) ∧ Real.sin (6883/2048) ≤ (-2174948961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9636329419/10000000000) ≤ Real.cos (1747/512) ∧ Real.cos (1747/512) ≤ (-4818164709/5000000000)) ∧ ((-1336147011/5000000000) ≤ Real.sin (1747/512) ∧ Real.sin (1747/512) ≤ (-2672294021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-4746439487/5000000000) ≤ Real.cos (7089/2048) ∧ Real.cos (7089/2048) ≤ (-9492878973/10000000000)) ∧ ((-196505097/625000000) ≤ Real.sin (7089/2048) ∧ Real.sin (7089/2048) ≤ (-3144081551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5094250067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1281474539/2500000000) := imul_nn (5094250067/10000000000) (1281474539/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4857687481/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4889558509/10000000000) := imul_nn (4857687481/10000000000) (4889558509/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15094250067/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3781474539/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4857687481/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4889558509/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (507100949/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (64561489/312500000) := imul_nn (507100949/2500000000) (64561489/312500000) hp3 hc3 (by norm_num)
  have hi3 : (5368121743/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5402191069/10000000000) := imul_nn (5368121743/10000000000) (5402191069/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17122653863/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4297966451/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1278226153/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5145874789/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (216433661/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125461837/5000000000) := imul_nn (216433661/10000000000) (125461837/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (7946767/16000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4995291357/10000000000) := imul_nn (7946767/16000000) (4995291357/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4334771881/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8721394739/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15192538599/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3057408187/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-897687431/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-17169437/200000000) := imul_px (-897687431/10000000000) (-17169437/200000000) hp5 hc5 (by norm_num)
  have hi5 : (4353656449/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4387938149/10000000000) := imul_nn (4353656449/10000000000) (4387938149/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16441400093/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4146079407/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2443274381/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4918744771/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-801144149/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1558292033/10000000000) := imul_px (-801144149/5000000000) (-1558292033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1864362399/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3768878221/10000000000) := imul_nn (1864362399/5000000000) (3768878221/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2967822359/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3005205119/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11637459923/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4688771461/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1024755103/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-125249537/625000000) := imul_px (-1024755103/5000000000) (-125249537/625000000) hp7 hc7 (by norm_num)
  have hi7 : (98490309/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3195065243/10000000000) := imul_nn (98490309/312500000) (3195065243/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12789601589/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13022033003/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13213304867/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6659730637/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2330878171/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2285556989/10000000000) := imul_px (-2330878171/10000000000) (-2285556989/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2636903139/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (167598537/625000000) := imul_nn (2636903139/10000000000) (167598537/625000000) hp8 hs8 (by norm_num)
  have hS8 : (5229361709/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5368238007/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29063512873/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1466024957/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-625847501/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-245850439/1000000000) := imul_px (-625847501/2500000000) (-245850439/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (2182173629/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2227634823/10000000000) := imul_nn (2182173629/10000000000) (2227634823/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3977666707/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1034746453/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15622843251/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31548133963/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2601489817/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2558025297/10000000000) := imul_px (-2601489817/10000000000) (-2558025297/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (222725917/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1826973677/10000000000) := imul_nn (222725917/1250000000) (1826973677/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5353843597/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5719946327/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16513746919/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (834377691/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-330727781/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2604640837/10000000000) := imul_px (-330727781/1250000000) (-2604640837/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1432466637/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1475984981/10000000000) := imul_nn (1432466637/10000000000) (1475984981/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2708021349/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (311530549/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1378398419/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34851092621/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2654048937/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1307529743/5000000000) := imul_px (-2654048937/10000000000) (-1307529743/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1124637671/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1166525373/10000000000) := imul_nn (1124637671/10000000000) (1166525373/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (13493103/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (125061501/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17792299073/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18008808997/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-659026049/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1299566779/5000000000) := imul_px (-659026049/2500000000) (-1299566779/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (4268423/50000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (894482011/10000000000) := imul_nn (4268423/50000000) (894482011/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-322766473/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1049443777/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18219141373/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7382420001/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1517641/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1524151/524288) := imul_nn (1517641/524288) (1524151/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5941/2048) (3255/524288) (by norm_num) hx14
  have hc14 : (-1945296259/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-303021653/312500000) := cos_encl2 _ (5941/2048) (isub (-1945296259/2000000000) (-303021653/312500000) (imul_py (-9711680679/10000000000) (-1213936689/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1850077/1250000000) (1850077/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2323618421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2444252749/10000000000) := sin_encl2 _ (5941/2048) (iadd (2323618421/10000000000) (2444252749/10000000000) (imul_nn (595978153/2500000000) (1191979279/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-60294191/10000000000) (60294191/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-324939109/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1282485129/5000000000) := imul_px (-324939109/1250000000) (-1282485129/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (614643797/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (326627189/5000000000) := imul_nn (614643797/10000000000) (326627189/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-323852791/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1165964453/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37052926543/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37565354383/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3114311/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3127993/1048576) := imul_nn (3114311/1048576) (3127993/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (381/128) (6841/1048576) (by norm_num) hx15
  have hc15 : (-4937425963/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9853206189/10000000000) := cos_encl2 _ (381/128) (isub (-4937425963/5000000000) (-9853206189/10000000000) (imul_py (-4932067011/5000000000) (-9863924093/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-669869/625000000) (669869/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1578431327/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1707175209/10000000000) := sin_encl2 _ (381/128) (iadd (1578431327/10000000000) (1707175209/10000000000) (imul_nn (821392893/5000000000) (6571283/40000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64354459/10000000000) (64354459/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-10198709/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1258657619/5000000000) := imul_px (-10198709/40000000) (-1258657619/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (201630269/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (220395497/5000000000) := imul_nn (201630269/5000000000) (220395497/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3865660953/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-143623461/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37456187081/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38006145377/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3188911/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3202897/1048576) := imul_nn (3188911/1048576) (3202897/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3121/1024) (6993/1048576) (by norm_num) hx16
  have hc16 : (-9962337689/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1989926263/2000000000) := cos_encl2 _ (3121/1024) (isub (-9962337689/10000000000) (-1989926263/2000000000) (imul_py (-1991219041/2000000000) (-9955873799/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1560621/2500000000) (1560621/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (217405039/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1002436257/10000000000) := sin_encl2 _ (3121/1024) (iadd (217405039/2500000000) (1002436257/10000000000) (imul_nn (468008899/5000000000) (187207723/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-33198821/5000000000) (33198821/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-249058561/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-246061231/1000000000) := imul_px (-249058561/1000000000) (-246061231/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (4301261/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (7831537/312500000) := imul_nn (4301261/200000000) (7831537/312500000) hp16 hs16 (by norm_num)
  have hS16 : (-2555476879/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-120522317/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (37671250131/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38256754561/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1629253/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1636283/524288) := imul_nn (1629253/524288) (1636283/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3189/1024) (3515/524288) (by norm_num) hx17
  have hc17 : (-1999619331/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9994207217/10000000000) := cos_encl2 _ (3189/1024) (isub (-1999619331/2000000000) (-9994207217/10000000000) (imul_py (-1999252853/2000000000) (-9996039607/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-183239/1000000000) (183239/1000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (206289969/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (340332631/10000000000) := sin_encl2 _ (3189/1024) (iadd (206289969/10000000000) (340332631/10000000000) (imul_nn (68327057/2500000000) (68328593/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67018259/10000000000) (67018259/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2424896071/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1198635643/5000000000) := imul_px (-2424896071/10000000000) (-1198635643/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (9896393/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (82542837/10000000000) := imul_nn (9896393/2000000000) (82542837/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-12646803587/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6019528323/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (589386439/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (19169648699/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (831095/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (834697/262144) := imul_nn (831095/262144) (834697/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6507/2048) (1801/262144) (by norm_num) hx18
  have hc18 : (-2499023451/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9990960011/10000000000) := cos_encl2 _ (6507/2048) (isub (-2499023451/2500000000) (-9990960011/10000000000) (imul_py (-1998728967/2000000000) (-499670449/500000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2448969/10000000000) (2448969/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-106279477/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-14389571/500000000) := sin_encl2 _ (6507/2048) (iadd (-106279477/2500000000) (-14389571/500000000) (imul_py (-356458871/10000000000) (-356450457/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68659037/10000000000) (68659037/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-471220651/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2328452073/10000000000) := imul_px (-471220651/2000000000) (-2328452073/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-10020131/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-13414297/2000000000) := imul_px (-10020131/1000000000) (-13414297/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-7501453421/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14367508719/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (18810265393/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (38272225913/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1693283/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1700765/524288) := imul_nn (1693283/524288) (1700765/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6629/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-9961480757/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2486914673/2500000000) := cos_encl2 _ (6629/2048) (isub (-9961480757/10000000000) (-2486914673/2500000000) (imul_py (-9954696433/10000000000) (-1244305377/1250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1696081/2500000000) (1696081/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-510914877/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-10996803/125000000) := sin_encl2 _ (6629/2048) (iadd (-510914877/5000000000) (-10996803/125000000) (imul_py (-9507991/100000000) (-475387447/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-35515327/5000000000) (35515327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2285322009/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1128024891/5000000000) := imul_px (-2285322009/10000000000) (-1128024891/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-234423987/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-49879747/2500000000) := imul_px (-234423987/10000000000) (-49879747/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-17288228851/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-16623558501/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (37386106799/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1522908277/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3445561/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3460295/1048576) := imul_nn (3445561/1048576) (3460295/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (843/256) (7367/1048576) (by norm_num) hx20
  have hc20 : (-4948119847/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1974961267/2000000000) := cos_encl2 _ (843/256) (isub (-4948119847/5000000000) (-1974961267/2000000000) (imul_py (-4942822503/5000000000) (-9885401023/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-82771/78125000) (82771/78125000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-157744011/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1438495369/10000000000) := sin_encl2 _ (843/256) (iadd (-157744011/1000000000) (-1438495369/10000000000) (imul_py (-1507986349/10000000000) (-150794913/1000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-69453761/10000000000) (69453761/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-553216979/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-43647683/200000000) := imul_px (-553216979/2500000000) (-43647683/200000000) hp20 hc20 (by norm_num)
  have hi20 : (-352726563/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-79478761/2500000000) := imul_px (-352726563/10000000000) (-79478761/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-19501096767/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-18805942651/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (9258345059/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (37754791881/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (2332377653/2500000000) (304704637/312500000) hM hS20 (by norm_num)
  have e2 := imul_nn (20310494473/5000000000) (10397315733/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-553216979/125000000) (-43647683/10000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (2846570619/5000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (1923032079/2500000000) := iadd (2846570619/5000000000) (1923032079/2500000000) (iadd (24975249779/5000000000) (12834952829/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5370419227/2500000000) (-4125553669/2000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-18877395941/10000000000) (-4593007119/2500000000) hM hI20 (by norm_num)
  have f3 := icmul (-352726563/500000000) (-79478761/125000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (101520389/312500000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (663019857/1250000000) := isub (101520389/312500000) (663019857/1250000000) (isub (-194353027/625000000) (-437593101/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2846570619/5000000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (101520389/312500000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (1/2) (129/256) (141/128) (1875751/8388608) (2846570619/5000000000) (101520389/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2540237731/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1278009467/2500000000) := imul_nn (2540237731/5000000000) (1278009467/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4844552529/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4876337277/10000000000) := imul_nn (4844552529/10000000000) (4876337277/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7540237731/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3778009467/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4844552529/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4876337277/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (10098589/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2057120509/10000000000) := imul_nn (10098589/50000000) (2057120509/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2672567233/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1075811429/2000000000) := imul_nn (2672567233/5000000000) (1075811429/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8550096631/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17169158377/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2037937399/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5127697211/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (215264811/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (31196069/1250000000) := imul_nn (215264811/10000000000) (31196069/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2469953277/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4968314101/10000000000) := imul_nn (2469953277/5000000000) (4968314101/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17315458073/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17418726929/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15129593549/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15223708523/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-446030711/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-10663647/125000000) := imul_px (-446030711/5000000000) (-10663647/125000000) hp5 hc5 (by norm_num)
  have hi5 : (1081592961/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (872087591/2000000000) := imul_nn (1081592961/2500000000) (872087591/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (16423396651/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16565635169/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19455965393/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9792073239/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1591112963/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-96713969/625000000) := imul_px (-1591112963/10000000000) (-96713969/625000000) hp6 hc6 (by norm_num)
  have hi6 : (3702718277/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1871295883/5000000000) := imul_nn (3702718277/10000000000) (1871295883/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1854035461/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3003642333/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2315868367/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5831684561/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1016995257/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1988817689/10000000000) := imul_px (-1016995257/5000000000) (-1988817689/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (625564847/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (39635887/125000000) := imul_nn (625564847/2000000000) (39635887/125000000) hp7 hs7 (by norm_num)
  have hS7 : (6399146587/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1628674247/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5257301581/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6624402301/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2312021759/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2267066737/10000000000) := imul_px (-2312021759/10000000000) (-2267066737/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1307785241/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2659883089/10000000000) := imul_nn (1307785241/5000000000) (2659883089/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2097254283/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10762327239/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28902078387/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29157492293/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2481995459/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2437493669/10000000000) := imul_px (-2481995459/10000000000) (-2437493669/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2163524469/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1104298473/5000000000) := imul_nn (2163524469/10000000000) (1104298473/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2001068989/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (832483357/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3883200357/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31366089239/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2578195963/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1267559971/5000000000) := imul_px (-2578195963/10000000000) (-1267559971/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (882926239/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (905307437/5000000000) := imul_nn (882926239/5000000000) (905307437/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5426079993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1447428407/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16415727667/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33176704113/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2621155567/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1290178597/5000000000) := imul_px (-2621155567/10000000000) (-1290178597/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1419111433/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1462224551/10000000000) := imul_nn (1419111433/10000000000) (1462224551/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1402462213/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1604678217/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34250566767/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4329866083/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1314205687/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-323724821/1250000000) := imul_px (-1314205687/5000000000) (-323724821/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (111377391/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1155256979/10000000000) := imul_nn (111377391/1000000000) (1155256979/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (44128263/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (309778933/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35364340677/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35794185643/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-81556999/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-102928887/400000000) := imul_px (-81556999/312500000) (-102928887/400000000) hp13 hc13 (by norm_num)
  have hi13 : (422587007/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (885564613/10000000000) := imul_nn (422587007/5000000000) (885564613/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-608327729/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1953664309/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36209514691/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2292484391/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14 : (1517641/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1524151/524288) := imul_nn (1517641/524288) (1524151/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5941/2048) (3255/524288) (by norm_num) hx14
  have hc14 : (-1945296259/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-303021653/312500000) := cos_encl2 _ (5941/2048) (isub (-1945296259/2000000000) (-303021653/312500000) (imul_py (-9711680679/10000000000) (-1213936689/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1850077/1250000000) (1850077/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2323618421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2444252749/10000000000) := sin_encl2 _ (5941/2048) (iadd (2323618421/10000000000) (2444252749/10000000000) (imul_nn (595978153/2500000000) (1191979279/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-60294191/10000000000) (60294191/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2572852789/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-158666503/625000000) := imul_px (-2572852789/10000000000) (-158666503/625000000) hp14 hc14 (by norm_num)
  have hi14 : (15208501/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (161638683/2500000000) := imul_nn (15208501/250000000) (161638683/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1001232741/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4492328357/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36817854731/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9331576247/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15 : (3114311/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3127993/1048576) := imul_nn (3114311/1048576) (3127993/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (381/128) (6841/1048576) (by norm_num) hx15
  have hc15 : (-4937425963/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9853206189/10000000000) := cos_encl2 _ (381/128) (isub (-4937425963/5000000000) (-9853206189/10000000000) (imul_py (-4932067011/5000000000) (-9863924093/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-669869/625000000) (669869/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1578431327/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1707175209/10000000000) := sin_encl2 _ (381/128) (iadd (1578431327/10000000000) (1707175209/10000000000) (imul_nn (821392893/5000000000) (6571283/40000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64354459/10000000000) (64354459/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-100913931/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-622706597/2500000000) := imul_px (-100913931/400000000) (-622706597/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (79803433/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (436152771/10000000000) := imul_nn (79803433/2000000000) (436152771/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-376450599/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1396630949/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (4652108987/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37762457759/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16 : (3188911/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3202897/1048576) := imul_nn (3188911/1048576) (3202897/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3121/1024) (6993/1048576) (by norm_num) hx16
  have hc16 : (-9962337689/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1989926263/2000000000) := cos_encl2 _ (3121/1024) (isub (-9962337689/10000000000) (-1989926263/2000000000) (imul_py (-1991219041/2000000000) (-9955873799/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1560621/2500000000) (1560621/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (217405039/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1002436257/10000000000) := sin_encl2 _ (3121/1024) (iadd (217405039/2500000000) (1002436257/10000000000) (imul_nn (468008899/5000000000) (187207723/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-33198821/5000000000) (33198821/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1231878827/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1217053099/5000000000) := imul_px (-1231878827/5000000000) (-1217053099/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (53186589/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (123954843/5000000000) := imul_nn (53186589/2500000000) (123954843/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4996384817/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9417260943/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (9357404563/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7602073489/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17 : (1629253/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1636283/524288) := imul_nn (1629253/524288) (1636283/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3189/1024) (3515/524288) (by norm_num) hx17
  have hc17 : (-1999619331/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9994207217/10000000000) := cos_encl2 _ (3189/1024) (isub (-1999619331/2000000000) (-9994207217/10000000000) (imul_py (-1999252853/2000000000) (-9996039607/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-183239/1000000000) (183239/1000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (206289969/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (340332631/10000000000) := sin_encl2 _ (3189/1024) (iadd (206289969/10000000000) (340332631/10000000000) (imul_nn (68327057/2500000000) (68328593/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67018259/10000000000) (67018259/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2398207211/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-237088649/1000000000) := imul_px (-2398207211/10000000000) (-237088649/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (24468679/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (16326871/2000000000) := imul_nn (24468679/5000000000) (16326871/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-2478195369/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-11788147433/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3747855561/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (190460009/50000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (2900989407/5000000000) (614708617/1000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (10277322671/2500000000) (41960720733/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-40769522587/10000000000) (-4030507033/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6141746911/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7802736573/10000000000) := iadd (6141746911/10000000000) (7802736573/10000000000) (iadd (23455634749/5000000000) (48107806903/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13649435431/10000000000) (-2586024843/2000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-9448602009/5000000000) (-18446476589/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (415967543/5000000000) (277556807/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3409257123/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5135144717/10000000000) := isub (3409257123/10000000000) (5135144717/10000000000) (isub (2398520579/5000000000) (5967079803/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6141746911/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3409257123/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (129/256) (65/128) (141/128) (2012145/8388608) (6141746911/10000000000) (3409257123/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5078379199/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5108393043/10000000000) := imul_nn (5078379199/10000000000) (5108393043/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4875991857/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2453064109/5000000000) := imul_nn (4875991857/10000000000) (2453064109/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15078379199/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15108393043/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4875991857/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2453064109/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (499831007/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1018570527/5000000000) := imul_nn (499831007/2500000000) (1018570527/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1075806647/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1082622907/2000000000) := imul_nn (1075806647/2000000000) (1082622907/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17077703227/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17145534097/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2563756273/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10319242753/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (46248021/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43824061/2000000000) := imul_nn (46248021/2500000000) (43824061/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (993643567/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (499656797/1000000000) := imul_nn (993643567/2000000000) (499656797/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17262695311/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8682327201/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15223242927/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15315810723/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-932350813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-223012521/2500000000) := imul_px (-932350813/10000000000) (-223012521/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (434645643/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2190576003/5000000000) := imul_nn (434645643/1000000000) (2190576003/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8165172249/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8236302159/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19569699357/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19696962729/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-40825839/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-794835221/5000000000) := imul_px (-40825839/250000000) (-794835221/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1857774227/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (375556367/1000000000) := imul_nn (1857774227/5000000000) (375556367/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (7348655469/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3720733469/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23285247811/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23452526399/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2077258203/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1015933839/5000000000) := imul_px (-2077258203/10000000000) (-1015933839/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1566873391/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1588569587/5000000000) := imul_nn (1566873391/5000000000) (1588569587/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2524010547/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6425533099/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26418994593/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26629665573/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2356680021/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2311470459/10000000000) := imul_px (-2356680021/10000000000) (-2311470459/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (16339013/62500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (664726097/2500000000) := imul_nn (16339013/62500000) (664726097/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5131686357/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10539595739/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29033236673/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29288569961/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2525927217/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2480921207/10000000000) := imul_px (-2525927217/10000000000) (-2480921207/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (431298991/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1101103143/5000000000) := imul_nn (431298991/2000000000) (1101103143/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (7737445497/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2014668633/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7797432907/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31490776247/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-524112243/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-644354699/2500000000) := imul_px (-524112243/2000000000) (-644354699/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1754143807/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (359801367/2000000000) := imul_nn (1754143807/10000000000) (359801367/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2558442141/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (685156967/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6588775087/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16644891541/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2661907653/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2620883763/10000000000) := imul_px (-2661907653/10000000000) (-2620883763/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1402915473/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1446390713/10000000000) := imul_nn (1402915473/10000000000) (1446390713/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2454976629/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2860371973/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8586697727/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6947234759/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2667229011/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-525672569/2000000000) := imul_px (-2667229011/10000000000) (-525672569/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1093631541/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (567815343/5000000000) := imul_nn (1093631541/10000000000) (567815343/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-106126191/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (29001141/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35440422449/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35871804481/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-529282369/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2609771529/10000000000) := imul_px (-529282369/2000000000) (-2609771529/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (410915839/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (215575081/2500000000) := imul_nn (410915839/5000000000) (215575081/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2858664227/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2377762401/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36262254127/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7346820961/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3047911/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061273/1048576) := imul_nn (3047911/1048576) (3061273/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2983/1024) (6681/1048576) (by norm_num) hx14
  have hc14 : (-4877245187/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9725426811/10000000000) := cos_encl2 _ (2983/1024) (isub (-4877245187/5000000000) (-9725426811/10000000000) (imul_py (-1948011489/2000000000) (-486992987/500000000) pt101.1 hd14.1 (by norm_num)) (imul_px (-14432929/10000000000) (14432929/10000000000) pt101.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2203128357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1163645927/5000000000) := sin_encl2 _ (2983/1024) (iadd (2203128357/10000000000) (1163645927/5000000000) (imul_nn (453037423/2000000000) (283154137/1250000000) pt101.2 hd14.1 (by norm_num)) (imul_nx (-31029379/5000000000) (31029379/5000000000) pt101.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2606998617/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2572570957/10000000000) := imul_px (-2606998617/10000000000) (-2572570957/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (72846469/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (621995247/10000000000) := imul_nn (72846469/1250000000) (621995247/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1366415711/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2475166679/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36845025879/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9339025013/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (390953/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (392663/131072) := imul_nn (390953/131072) (392663/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3061/1024) (855/131072) (by norm_num) hx15
  have hc15 : (-1236761663/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-493704289/500000000) := cos_encl2 _ (3061/1024) (isub (-1236761663/1250000000) (-493704289/500000000) (imul_py (-9884194689/10000000000) (-1976796879/2000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-1979723/2000000000) (1979723/2000000000) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (363238817/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (790969687/5000000000) := sin_encl2 _ (3061/1024) (iadd (363238817/2500000000) (790969687/5000000000) (imul_nn (758715589/5000000000) (189682933/1250000000) pt102.2 hd15.1 (by norm_num)) (imul_nx (-6447591/1000000000) (6447591/1000000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-510929071/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-504529919/2000000000) := imul_px (-510929071/2000000000) (-504529919/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (92800921/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (204227611/5000000000) := imul_nn (92800921/2500000000) (204227611/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8020308199/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7472982953/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37216229563/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18882277637/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (400283/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (402021/131072) := imul_nn (400283/131072) (402021/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1567/512) (869/131072) (by norm_num) hx16
  have hc16 : (-2493135823/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9961589411/10000000000) := cos_encl2 _ (1567/512) (isub (-2493135823/2500000000) (-9961589411/10000000000) (imul_py (-4983587941/5000000000) (-9966956821/10000000000) pt103.1 hd16.1 (by norm_num)) (imul_px (-536741/1000000000) (536741/1000000000) pt103.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (743471229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (875652657/10000000000) := sin_encl2 _ (1567/512) (iadd (743471229/10000000000) (875652657/10000000000) (imul_nn (404776523/5000000000) (20239271/250000000) pt103.2 hd16.1 (by norm_num)) (imul_nx (-66081817/10000000000) (66081817/10000000000) pt103.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-623284253/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-246356963/1000000000) := imul_px (-623284253/2500000000) (-246356963/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (11491597/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (218913269/10000000000) := imul_nn (11491597/625000000) (218913269/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-10513445211/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9936552583/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7480019023/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37983468543/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (818057/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (821623/262144) := imul_nn (818057/262144) (821623/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6405/2048) (1783/262144) (by norm_num) hx17
  have hc17 : (-1249995151/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62486281/62500000) := cos_encl2 _ (6405/2048) (isub (-1249995151/1250000000) (-62486281/62500000) (imul_py (-1249874841/1250000000) (-124984593/125000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-12031/125000000) (12031/125000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (36747617/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (209516993/10000000000) := sin_encl2 _ (6405/2048) (iadd (36747617/5000000000) (209516993/10000000000) (imul_nn (35376119/2500000000) (141507751/10000000000) pt104.2 hd17.1 (by norm_num)) (imul_nx (-34004621/5000000000) (34004621/5000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2425348291/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2398134263/10000000000) := imul_px (-2425348291/10000000000) (-2398134263/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (17629013/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (25407683/5000000000) := imul_nn (17629013/10000000000) (25407683/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-6469396751/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6167343423/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1169303879/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (38034283909/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3338587/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3353253/1048576) := imul_nn (3338587/1048576) (3353253/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6535/2048) (7333/1048576) (by norm_num) hx18
  have hc18 : (-9991285599/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-624009077/625000000) := cos_encl2 _ (6535/2048) (isub (-9991285599/10000000000) (-624009077/625000000) (imul_py (-9987837533/10000000000) (-4993796649/5000000000) pt105.1 hd18.1 (by norm_num)) (imul_nx (-1724033/5000000000) (1724033/5000000000) pt105.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-112580209/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-423193223/10000000000) := sin_encl2 _ (6535/2048) (iadd (-112580209/2000000000) (-423193223/10000000000) (imul_py (-493053163/10000000000) (-98608221/2000000000) pt105.2 hd18.1 (by norm_num)) (imul_nx (-34923941/5000000000) (34923941/5000000000) pt105.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-47099399/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2326863849/10000000000) := imul_px (-47099399/200000000) (-2326863849/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-1061417/80000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-98627673/10000000000) := imul_px (-1061417/80000000) (-98627673/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3823440863/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2932310139/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (37285047003/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (9483914059/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3401039/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3415729/1048576) := imul_nn (3401039/1048576) (3415729/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6657/2048) (7345/1048576) (by norm_num) hx19
  have hc19 : (-9948380067/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9932910613/10000000000) := cos_encl2 _ (6657/2048) (isub (-9948380067/10000000000) (-9932910613/10000000000) (imul_py (-124259591/125000000) (-49702617/50000000) pt106.1 hd19.1 (by norm_num)) (imul_nx (-7612787/10000000000) (7612787/10000000000) pt106.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-578218917/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-127143279/1250000000) := sin_encl2 _ (6657/2048) (iadd (-578218917/5000000000) (-127143279/1250000000) (imul_py (-217361073/2000000000) (-1086778701/10000000000) pt106.2 hd19.1 (by norm_num)) (imul_nx (-69632469/10000000000) (69632469/10000000000) pt106.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2282316503/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-563176259/2500000000) := imul_px (-2282316503/10000000000) (-563176259/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-13265261/500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-115340333/5000000000) := imul_px (-13265261/500000000) (-115340333/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3515215991/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-16914255731/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (37019741783/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3770497557/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1730143/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1737633/524288) := imul_nn (1730143/524288) (1737633/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6773/2048) (3745/524288) (by norm_num) hx20
  have hc20 : (-9875071689/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9851279339/10000000000) := cos_encl2 _ (6773/2048) (isub (-9875071689/10000000000) (-9851279339/10000000000) (imul_py (-616456333/625000000) (-98630497/100000000) pt107.1 hd20.1 (by norm_num)) (imul_nx (-11770361/10000000000) (11770361/10000000000) pt107.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-859133267/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-315463393/2000000000) := sin_encl2 _ (6773/2048) (iadd (-859133267/5000000000) (-315463393/2000000000) (imul_py (-1647812769/10000000000) (-164777073/1000000000) pt107.2 hd20.1 (by norm_num)) (imul_nx (-14090753/2000000000) (14090753/2000000000) pt107.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2208134603/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-27214807/125000000) := imul_px (-2208134603/10000000000) (-27214807/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-384216329/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-348595347/10000000000) := imul_px (-384216329/10000000000) (-348595347/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-9892107279/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19091440291/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (18317762727/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (37356380223/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp109 rp110 h1 h2
  have hx21 : (439573/131072) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (441451/131072) := imul_nn (439573/131072) (441451/131072) hT hL21 (by norm_num)
  have hd21 := dtrig _ (6883/2048) (939/131072) (by norm_num) hx21
  have hc21 : (-122202449/125000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9744782771/10000000000) := cos_encl2 _ (6883/2048) (isub (-122202449/125000000) (-9744782771/10000000000) (imul_py (-4880307291/5000000000) (-9760364109/10000000000) pt108.1 hd21.1 (by norm_num)) (imul_nx (-7790669/5000000000) (7790669/5000000000) pt108.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-112243701/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-210496809/1000000000) := sin_encl2 _ (6883/2048) (iadd (-112243701/500000000) (-210496809/1000000000) (imul_py (-1087474481/5000000000) (-543723287/2500000000) pt108.2 hd21.1 (by norm_num)) (imul_nx (-34962529/5000000000) (34962529/5000000000) pt108.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2133342201/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2101344709/10000000000) := imul_px (-2133342201/10000000000) (-2101344709/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-489871983/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-90782189/2000000000) := imul_px (-489871983/10000000000) (-90782189/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-21917556759/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4238557/2000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (36145653471/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (18451234639/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp112 rp113 h1 h2
  have hx22 : (1785071/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1792785/524288) := imul_nn (1785071/524288) (1792785/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1747/512) (3857/524288) (by norm_num) hx22
  have hc22 : (-4827994267/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4808204771/5000000000) := cos_encl2 _ (1747/512) (isub (-4827994267/5000000000) (-4808204771/5000000000) (imul_py (-9636329419/10000000000) (-9636068657/10000000000) pt111.1 hd22.1 (by norm_num)) (imul_nx (-3931823/2000000000) (3931823/2000000000) pt111.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-342898133/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300665333/5000000000) := sin_encl2 _ (1747/512) (iadd (-342898133/1250000000) (-1300665333/5000000000) (imul_py (-1336147011/5000000000) (-668055427/2500000000) pt111.2 hd22.1 (by norm_num)) (imul_nx (-35445521/5000000000) (35445521/5000000000) pt111.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-2058665129/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-506404457/2500000000) := imul_px (-2058665129/10000000000) (-506404457/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-116969887/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-547948977/10000000000) := imul_px (-116969887/2000000000) (-547948977/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-374628467/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5804600707/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (8890201009/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (36354520301/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp115 rp116 h1 h2
  have hx23 : (3621721/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3637415/1048576) := imul_nn (3621721/1048576) (3637415/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7089/2048) (7847/1048576) (by norm_num) hx23
  have hc23 : (-9516407653/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9469084481/10000000000) := cos_encl2 _ (7089/2048) (isub (-9516407653/10000000000) (-9469084481/10000000000) (imul_py (-4746439487/5000000000) (-237315329/250000000) pt114.1 hd23.1 (by norm_num)) (imul_nx (-23528679/10000000000) (23528679/10000000000) pt114.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-643024269/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3072953719/10000000000) := sin_encl2 _ (7089/2048) (iadd (-643024269/2000000000) (-3072953719/10000000000) (imul_py (-196505097/625000000) (-392999189/1250000000) pt114.2 hd23.1 (by norm_num)) (imul_nx (-71039793/10000000000) (71039793/10000000000) pt114.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-992154831/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1950403669/10000000000) := imul_px (-992154831/5000000000) (-1950403669/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-670399649/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1977983/31250000) := imul_px (-670399649/10000000000) (-1977983/31250000) hp23 hs23 (by norm_num)
  have hS23 : (-519210631/200000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25168806497/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (34890404387/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (35721565741/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp118 rp119 h1 h2
  have hx24 : (114715/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (115205/32768) := imul_nn (114715/32768) (115205/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7185/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-2340483627/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-9308058237/10000000000) := cos_encl2 _ (7185/2048) (isub (-2340483627/2500000000) (-9308058237/10000000000) (imul_py (-4667563419/5000000000) (-9334865907/10000000000) pt117.1 hd24.1 (by norm_num)) (imul_nx (-2680767/1000000000) (2680767/1000000000) pt117.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-456905087/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-3515546599/10000000000) := sin_encl2 _ (7185/2048) (iadd (-456905087/1250000000) (-3515546599/10000000000) (imul_py (-3585443757/10000000000) (-1792671769/5000000000) pt117.2 hd24.1 (by norm_num)) (imul_nx (-69796939/10000000000) (69796939/10000000000) pt117.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-382199613/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1876556833/10000000000) := imul_px (-382199613/2000000000) (-1876556833/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-373061673/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-88594243/1250000000) := imul_px (-373061673/5000000000) (-88594243/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-5574305923/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-2704536333/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (34144281041/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (35012811797/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (6708517857/5000000000) (1741970601/1250000000) hM hS24 (by norm_num)
  have e2 := imul_nn (587688431/156250000) (38732923051/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (-1146598839/250000000) (-5629670499/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2582570869/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (7631323867/10000000000) := iadd (2582570869/5000000000) (7631323867/10000000000) (iadd (25514547649/5000000000) (52668687859/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30832879637/10000000000) (-29792158043/10000000000) hT hS24 (by norm_num)
  have f2 := imul_py (-17506405899/10000000000) (-8469382211/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (-1119185019/625000000) (-265782729/156250000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3115979441/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (35132551/62500000) := isub (3115979441/10000000000) (35132551/62500000) (isub (-2778823043/2000000000) (-767859509/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2582570869/5000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3115979441/10000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (1/2) (129/256) (177/160) (3424637/16777216) (2582570869/5000000000) (3115979441/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5064647507/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (636822511/1250000000) := imul_nn (5064647507/10000000000) (636822511/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4862807411/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2446431091/5000000000) := imul_nn (4862807411/10000000000) (2446431091/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15064647507/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1886822511/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4862807411/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2446431091/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1990762557/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2028417359/10000000000) := imul_nn (1990762557/10000000000) (2028417359/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5355999233/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2694966917/5000000000) := imul_nn (5355999233/10000000000) (2694966917/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1065963129/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17122997447/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2554701661/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (642674751/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (91996517/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (217936937/10000000000) := imul_nn (91996517/5000000000) (217936937/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (154418343/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4969583819/10000000000) := imul_nn (154418343/312500000) (4969583819/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8619701549/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1083808399/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (758009681/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3050475967/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-926507561/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-886459557/10000000000) := imul_px (-926507561/10000000000) (-886459557/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1079804237/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4353694341/10000000000) := imul_nn (1079804237/2500000000) (4353694341/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16312895537/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16454474827/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2434926321/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (306344909/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-405410947/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-78929153/500000000) := imul_px (-405410947/2500000000) (-78929153/500000000) hp6 hc6 (by norm_num)
  have hi6 : (1844816917/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3729370079/10000000000) := imul_nn (1844816917/5000000000) (3729370079/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14691251749/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14875891767/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11584522201/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4667088851/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-257691049/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-403296339/2000000000) := imul_px (-257691049/1250000000) (-403296339/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3110017001/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1576540317/5000000000) := imul_nn (3110017001/10000000000) (1576540317/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (12629723357/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1607426259/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26279061403/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26488524889/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2337614877/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1146385283/5000000000) := imul_px (-2337614877/10000000000) (-1146385283/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (162068297/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (26373943/100000000) := imul_nn (162068297/625000000) (26373943/100000000) hp8 hs8 (by norm_num)
  have hS8 : (32162839/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5283319753/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5774430831/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29125919189/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-78260627/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2459718909/10000000000) := imul_px (-78260627/312500000) (-2459718909/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2138065249/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1091692863/5000000000) := imul_nn (2138065249/10000000000) (1091692863/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (243367763/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8106920597/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7752554851/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6261860983/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1298548297/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-510867957/2000000000) := imul_px (-1298548297/5000000000) (-510867957/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1738436657/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (111431153/625000000) := imul_nn (1738436657/10000000000) (111431153/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2595335911/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1388145203/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32748656061/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33092203363/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2637091009/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2596448683/10000000000) := imul_px (-2637091009/10000000000) (-2596448683/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1389835781/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1432906187/10000000000) := imul_nn (1389835781/10000000000) (1432906187/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2553580813/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2956132129/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17069245921/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (690502191/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2641464131/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2602973419/10000000000) := imul_px (-2641464131/10000000000) (-2602973419/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1083067293/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1124660729/10000000000) := imul_nn (1083067293/10000000000) (1124660729/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-43941659/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (35315871/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7044311827/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35649770279/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2620028857/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1291877047/5000000000) := imul_px (-2620028857/10000000000) (-1291877047/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (406819321/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (213425939/2500000000) := imul_nn (406819321/5000000000) (213425939/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-108316487/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-278824423/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36035197777/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7300694807/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14 : (3047911/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061273/1048576) := imul_nn (3047911/1048576) (3061273/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2983/1024) (6681/1048576) (by norm_num) hx14
  have hc14 : (-4877245187/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9725426811/10000000000) := cos_encl2 _ (2983/1024) (isub (-4877245187/5000000000) (-9725426811/10000000000) (imul_py (-1948011489/2000000000) (-486992987/500000000) pt101.1 hd14.1 (by norm_num)) (imul_px (-14432929/10000000000) (14432929/10000000000) pt101.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2203128357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1163645927/5000000000) := sin_encl2 _ (2983/1024) (iadd (2203128357/10000000000) (1163645927/5000000000) (imul_nn (453037423/2000000000) (283154137/1250000000) pt101.2 hd14.1 (by norm_num)) (imul_nx (-31029379/5000000000) (31029379/5000000000) pt101.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1290130881/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1273093397/5000000000) := imul_px (-1290130881/5000000000) (-1273093397/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (576794873/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (153904047/2500000000) := imul_nn (576794873/10000000000) (153904047/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-5288173937/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2388391089/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (732239853/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37119090223/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15 : (390953/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (392663/131072) := imul_nn (390953/131072) (392663/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3061/1024) (855/131072) (by norm_num) hx15
  have hc15 : (-1236761663/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-493704289/500000000) := cos_encl2 _ (3061/1024) (isub (-1236761663/1250000000) (-493704289/500000000) (imul_py (-9884194689/10000000000) (-1976796879/2000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-1979723/2000000000) (1979723/2000000000) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (363238817/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (790969687/5000000000) := sin_encl2 _ (3061/1024) (iadd (363238817/2500000000) (790969687/5000000000) (imul_nn (758715589/5000000000) (189682933/1250000000) pt102.2 hd15.1 (by norm_num)) (imul_nx (-6447591/1000000000) (6447591/1000000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2527764103/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2496104613/10000000000) := imul_px (-2527764103/10000000000) (-2496104613/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (183648817/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (404157253/10000000000) := imul_nn (183648817/5000000000) (404157253/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-195398451/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7272886791/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9244822571/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9380811869/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16 : (400283/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (402021/131072) := imul_nn (400283/131072) (402021/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1567/512) (869/131072) (by norm_num) hx16
  have hc16 : (-2493135823/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9961589411/10000000000) := cos_encl2 _ (1567/512) (isub (-2493135823/2500000000) (-9961589411/10000000000) (imul_py (-4983587941/5000000000) (-9966956821/10000000000) pt103.1 hd16.1 (by norm_num)) (imul_px (-536741/1000000000) (536741/1000000000) pt103.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (743471229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (875652657/10000000000) := sin_encl2 _ (1567/512) (iadd (743471229/10000000000) (875652657/10000000000) (imul_nn (404776523/5000000000) (20239271/250000000) pt103.2 hd16.1 (by norm_num)) (imul_nx (-66081817/10000000000) (66081817/10000000000) pt103.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2466281573/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2437031661/10000000000) := imul_px (-2466281573/10000000000) (-2437031661/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (181884923/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (216555191/10000000000) := imul_nn (181884923/10000000000) (216555191/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-10282219613/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2427479613/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (37161175207/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37739802667/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17 : (818057/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (821623/262144) := imul_nn (818057/262144) (821623/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6405/2048) (1783/262144) (by norm_num) hx17
  have hc17 : (-1249995151/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62486281/62500000) := cos_encl2 _ (6405/2048) (isub (-1249995151/1250000000) (-62486281/62500000) (imul_py (-1249874841/1250000000) (-124984593/125000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-12031/125000000) (12031/125000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (36747617/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (209516993/10000000000) := sin_encl2 _ (6405/2048) (iadd (36747617/5000000000) (209516993/10000000000) (imul_nn (35376119/2500000000) (141507751/10000000000) pt104.2 hd17.1 (by norm_num)) (imul_nx (-34004621/5000000000) (34004621/5000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-479730891/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2371739969/10000000000) := imul_px (-479730891/2000000000) (-2371739969/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (3486997/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (25128041/5000000000) := imul_nn (3486997/2000000000) (25128041/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3170218517/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-12081658421/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2323663137/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37790058749/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp120 rp121 h1 h2
  have hx18 : (3338587/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3353253/1048576) := imul_nn (3338587/1048576) (3353253/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6535/2048) (7333/1048576) (by norm_num) hx18
  have hc18 : (-9991285599/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-624009077/625000000) := cos_encl2 _ (6535/2048) (isub (-9991285599/10000000000) (-624009077/625000000) (imul_py (-9987837533/10000000000) (-4993796649/5000000000) pt105.1 hd18.1 (by norm_num)) (imul_nx (-1724033/5000000000) (1724033/5000000000) pt105.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-112580209/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-423193223/10000000000) := sin_encl2 _ (6535/2048) (iadd (-112580209/2000000000) (-423193223/10000000000) (imul_py (-493053163/10000000000) (-98608221/2000000000) pt105.2 hd18.1 (by norm_num)) (imul_nx (-34923941/5000000000) (34923941/5000000000) pt105.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-582132733/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1150370043/5000000000) := imul_px (-582132733/2500000000) (-1150370043/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-32796893/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-97520377/10000000000) := imul_px (-32796893/2500000000) (-97520377/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3001881/2000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14382398507/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1852371131/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (9423134593/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (1415767353/2000000000) (1861518003/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (40810051479/10000000000) (1667894823/400000000) hT hI18 (by norm_num)
  have e3 := icmul (-5239194597/1250000000) (-10353330387/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1493832867/2500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (7730121039/10000000000) := iadd (1493832867/2500000000) (7730121039/10000000000) (iadd (11972222061/2500000000) (49143442587/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8302077141/5000000000) (-3168622171/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-4674758177/2500000000) (-227928479/125000000) hM hI18 (by norm_num)
  have f3 := icmul (-295172037/1250000000) (-877683393/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (423186353/1250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5217298149/10000000000) := isub (423186353/1250000000) (5217298149/10000000000) (isub (815062019/5000000000) (2855921853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1493832867/2500000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (423186353/1250000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (129/256) (65/128) (177/160) (1955017/8388608) (1493832867/2500000000) (423186353/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp122 rp123 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1266684579/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5098215171/10000000000) := imul_nn (1266684579/2500000000) (5098215171/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2415726649/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2431575951/5000000000) := imul_nn (2415726649/5000000000) (2431575951/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3766684579/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15098215171/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2415726649/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2431575951/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2011068819/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (512077887/2500000000) := imul_nn (2011068819/10000000000) (512077887/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2661122573/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1339005763/2500000000) := imul_nn (2661122573/5000000000) (1339005763/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3415561427/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17146526719/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2538424611/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5109587477/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp126 rp127 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (214102239/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (124110379/5000000000) := imul_nn (214102239/10000000000) (124110379/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (982645559/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2470741369/5000000000) := imul_nn (982645559/2000000000) (2470741369/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8645954687/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17394747477/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15066926239/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3790164423/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp128 rp129 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-221617707/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-84774529/1000000000) := imul_px (-221617707/2500000000) (-84774529/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4299257743/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1083277717/2500000000) := imul_nn (4299257743/10000000000) (1083277717/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (8202719273/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16547002187/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9683091991/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (243672107/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp130 rp131 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-197501941/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-153663081/1000000000) := imul_px (-197501941/1250000000) (-153663081/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1838446609/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3716488547/10000000000) := imul_nn (1838446609/5000000000) (3716488547/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7412711509/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15010371377/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57607693/25000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23210257107/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp132 rp133 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-504647117/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1973757423/10000000000) := imul_px (-504647117/2500000000) (-1973757423/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (24833111/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1573430041/5000000000) := imul_nn (24833111/80000000) (1573430041/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (256136691/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6518306977/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1045888643/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26357117189/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp134 rp135 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1146658711/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-224872643/1000000000) := imul_px (-1146658711/5000000000) (-224872643/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (129720541/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1319182271/5000000000) := imul_nn (129720541/500000000) (1319182271/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1314189641/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2696971881/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5748325379/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28995481731/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp136 rp137 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-153799/625000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2416662527/10000000000) := imul_px (-153799/625000) (-2416662527/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (429006941/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1094860993/5000000000) := imul_nn (429006941/2000000000) (1094860993/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1006591641/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8371224997/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (38608327/12500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31185203717/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-511022003/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-125621019/500000000) := imul_px (-511022003/2000000000) (-125621019/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1750040967/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (11215013/62500000) := imul_nn (1750040967/10000000000) (11215013/62500000) hp10 hs10 (by norm_num)
  have hS10 : (5497623113/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5858804617/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32636702567/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32979605797/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp140 rp141 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2596717977/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-63907517/250000000) := imul_px (-2596717977/10000000000) (-63907517/250000000) hp11 hc11 (by norm_num)
  have hi11 : (175735143/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1448591921/10000000000) := imul_nn (175735143/1250000000) (1448591921/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (181306571/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3302503937/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34042583711/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17214098859/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp142 rp143 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1301510753/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1282390953/5000000000) := imul_px (-1301510753/5000000000) (-1282390953/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (220603039/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (572048727/5000000000) := imul_nn (220603039/2000000000) (572048727/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (29788363/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (737722031/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17572799453/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8893073793/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp144 rp145 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1291903019/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2547568631/10000000000) := imul_px (-1291903019/5000000000) (-2547568631/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (209187029/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (438368109/5000000000) := imul_nn (209187029/2500000000) (438368109/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-285740301/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-9049233/50000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17991173511/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3644903139/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp146 rp147 h1 h2
  have hx14 : (1517641/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1524151/524288) := imul_nn (1517641/524288) (1524151/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5941/2048) (3255/524288) (by norm_num) hx14
  have hc14 : (-1945296259/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-303021653/312500000) := cos_encl2 _ (5941/2048) (isub (-1945296259/2000000000) (-303021653/312500000) (imul_py (-9711680679/10000000000) (-1213936689/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1850077/1250000000) (1850077/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2323618421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2444252749/10000000000) := sin_encl2 _ (5941/2048) (iadd (2323618421/10000000000) (2444252749/10000000000) (imul_nn (595978153/2500000000) (1191979279/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-60294191/10000000000) (60294191/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-509293153/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-628156937/2500000000) := imul_px (-509293153/2000000000) (-628156937/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (301050481/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (127984741/2000000000) := imul_nn (301050481/5000000000) (127984741/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4832388173/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1080618587/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2286527999/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7417791019/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15 : (3114311/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3127993/1048576) := imul_nn (3114311/1048576) (3127993/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (381/128) (6841/1048576) (by norm_num) hx15
  have hc15 : (-4937425963/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9853206189/10000000000) := cos_encl2 _ (381/128) (isub (-4937425963/5000000000) (-9853206189/10000000000) (imul_py (-4932067011/5000000000) (-9863924093/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-669869/625000000) (669869/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1578431327/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1707175209/10000000000) := sin_encl2 _ (381/128) (iadd (1578431327/10000000000) (1707175209/10000000000) (imul_nn (821392893/5000000000) (6571283/40000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64354459/10000000000) (64354459/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1248150617/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-308077063/1250000000) := imul_px (-1248150617/5000000000) (-308077063/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (4935231/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (43156329/1000000000) := imul_nn (4935231/125000000) (43156329/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7328689407/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1696772713/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1155602077/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7504103677/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (662801841/2000000000) (1803544659/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (20280816451/5000000000) (20665598017/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-3744451851/1000000000) (-924231189/250000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6431123597/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (249032431/312500000) := iadd (6431123597/10000000000) (249032431/312500000) (iadd (43875642107/10000000000) (5617285669/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-322920377/400000000) (-3722295139/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-18467130143/10000000000) (-18056282453/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (14805693/25000000) (129468987/200000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1754911839/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1020052533/2000000000) := isub (1754911839/5000000000) (1020052533/2000000000) (isub (2495818257/2500000000) (2204507973/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6431123597/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1754911839/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (65/128) (131/256) (141/128) (530147/2097152) (6431123597/10000000000) (1754911839/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp150 rp151 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5053038201/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1016886013/2000000000) := imul_nn (5053038201/10000000000) (1016886013/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4818389377/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2425001193/5000000000) := imul_nn (4818389377/10000000000) (2425001193/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15053038201/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3016886013/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4818389377/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2425001193/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp152 rp153 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2002456853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1019770063/5000000000) := imul_nn (2002456853/10000000000) (1019770063/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1059890757/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5333087117/10000000000) := imul_nn (1059890757/2000000000) (5333087117/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8527747527/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17123970191/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5058921581/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10183089503/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21294597/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (123440101/5000000000) := imul_nn (21294597/1000000000) (123440101/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4886693693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4914795483/10000000000) := imul_nn (4886693693/10000000000) (4914795483/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (269819391/156250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17370850393/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3000907371/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7548942493/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp156 rp157 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-88091517/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-33697293/400000000) := imul_px (-88091517/1000000000) (-33697293/400000000) hp5 hc5 (by norm_num)
  have hi5 : (106807839/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (86119091/200000000) := imul_nn (106807839/250000000) (86119091/200000000) hp5 hs5 (by norm_num)
  have hS5 : (8193762927/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4132104517/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3855370083/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1212739971/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp158 rp159 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-62759821/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-762956747/5000000000) := imul_px (-62759821/400000000) (-762956747/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3651248523/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (738113493/2000000000) := imul_nn (3651248523/10000000000) (738113493/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14818530329/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7501252287/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11464049469/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23094407001/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp160 rp161 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2003302777/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-979405739/5000000000) := imul_px (-2003302777/10000000000) (-979405739/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1540316653/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (48797353/156250000) := imul_nn (1540316653/5000000000) (48797353/156250000) hp7 hs7 (by norm_num)
  have hS7 : (400475861/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1630461637/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6502183061/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26217437593/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp162 rp163 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1137382383/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1115267257/5000000000) := imul_px (-1137382383/5000000000) (-1115267257/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2573422361/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2617020497/10000000000) := imul_nn (2573422361/10000000000) (2617020497/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5270231393/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5406579291/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5716430921/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2883445809/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-487950767/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2396009191/10000000000) := imul_px (-487950767/2000000000) (-2396009191/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (53167569/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2171008351/10000000000) := imul_nn (53167569/250000000) (2171008351/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8100708951/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8417149391/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6141771473/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31005466441/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2532231483/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2489923693/10000000000) := imul_px (-2532231483/10000000000) (-2489923693/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1734370769/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35566699/200000000) := imul_nn (1734370769/10000000000) (35566699/200000000) hp10 hs10 (by norm_num)
  have hS10 : (1392119367/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2963612849/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16221614067/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32783801391/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1286254479/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1266234089/5000000000) := imul_px (-1286254479/5000000000) (-1266234089/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1392774053/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1435086801/10000000000) := imul_nn (1392774053/10000000000) (1435086801/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (299596851/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (42434469/125000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33836002187/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33416883/9765625) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp170 rp171 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1288938571/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-101600271/400000000) := imul_px (-1288938571/5000000000) (-101600271/400000000) hp12 hc12 (by norm_num)
  have hi12 : (1092360353/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (226609167/2000000000) := imul_nn (1092360353/10000000000) (226609167/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (52261421/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (170950149/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1746418127/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35351934027/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2558047007/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2522171233/10000000000) := imul_px (-2558047007/10000000000) (-2522171233/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (207101587/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (108499459/1250000000) := imul_nn (207101587/2500000000) (108499459/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2139955639/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-208427561/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4469596111/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36219929699/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (403828399/5000000000) (208980043/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (19610352937/5000000000) (3989851631/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-33254611091/10000000000) (-32788226029/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6773751581/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (254849703/312500000) := iadd (6773751581/10000000000) (254849703/312500000) (iadd (2501772667/625000000) (1637736661/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-589323721/2500000000) (-1828951847/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-17685512549/10000000000) (-1731968493/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (2692320631/2500000000) (1410492967/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (367844631/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2543639089/5000000000) := isub (367844631/1000000000) (2543639089/5000000000) (isub (7481195023/5000000000) (7928280351/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6773751581/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (367844631/1000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (131/256) (33/64) (141/128) (4515381/16777216) (6773751581/10000000000) (367844631/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp122 rp123 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (126273829/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1270201149/2500000000) := imul_nn (126273829/250000000) (1270201149/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (242482941/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (39037057/80000000) := imul_nn (242482941/500000000) (39037057/80000000) hp2 hs2 (by norm_num)
  have hS2 : (376273829/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3770201149/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (242482941/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (39037057/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (198223757/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (201973131/1000000000) := imul_nn (198223757/1000000000) (201973131/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5333063387/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1073370633/2000000000) := imul_nn (5333063387/10000000000) (1073370633/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1703319073/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8550267953/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10182722207/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1024648529/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp126 rp127 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3659987/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (21675997/1000000000) := imul_nn (3659987/200000000) (21675997/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2457350111/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4942745599/10000000000) := imul_nn (2457350111/5000000000) (4942745599/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (26900297/15625000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4329323969/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15097422429/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15189230889/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp128 rp129 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-920701091/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-176180793/2000000000) := imul_px (-920701091/10000000000) (-176180793/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4292147687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4326409517/10000000000) := imul_nn (4292147687/10000000000) (4326409517/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16295488989/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16436391911/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4847392529/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9757820203/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp130 rp131 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-402583353/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-19594663/125000000) := imul_px (-402583353/2500000000) (-19594663/125000000) hp6 hc6 (by norm_num)
  have hi6 : (3663900033/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (925839769/2500000000) := imul_nn (3663900033/10000000000) (925839769/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (14685155577/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14868818871/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23053470149/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11609499741/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp132 rp133 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2045917821/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-400242389/2000000000) := imul_px (-2045917821/10000000000) (-400242389/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1543233243/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (312920447/1000000000) := imul_nn (1543233243/5000000000) (312920447/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (3159809439/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6433803463/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5227987327/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1646762747/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp134 rp135 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-231870349/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1137111159/5000000000) := imul_px (-231870349/1000000000) (-1137111159/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2572114933/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (327007211/1250000000) := imul_nn (2572114933/10000000000) (327007211/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (5160267133/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (331043269/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1794503223/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (724106541/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp136 rp137 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-496587529/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2438697827/10000000000) := imul_px (-496587529/2000000000) (-2438697827/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1059896531/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (86589049/400000000) := imul_nn (1059896531/5000000000) (86589049/400000000) hp9 hs9 (by norm_num)
  have hS9 : (7837596621/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8154686781/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3083184463/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6225797573/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-643460351/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-79108379/312500000) := imul_px (-643460351/2500000000) (-79108379/312500000) hp10 hc10 (by norm_num)
  have hi10 : (430717657/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (353386767/2000000000) := imul_nn (430717657/2500000000) (353386767/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5263755217/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5623218653/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16277357629/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (328959217/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp140 rp141 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-52250097/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51444843/200000000) := imul_px (-52250097/200000000) (-51444843/200000000) hp11 hc11 (by norm_num)
  have hi11 : (1376878427/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1419546899/10000000000) := imul_nn (1376878427/10000000000) (1419546899/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2651250367/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3050976503/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6786318737/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34315468599/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp142 rp143 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2615948177/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2577829493/10000000000) := imul_px (-2615948177/10000000000) (-2577829493/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (214521039/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1113796757/10000000000) := imul_nn (214521039/2000000000) (1113796757/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (3530219/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (47314701/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (218776243/62500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8857316339/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp144 rp145 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-324238649/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-79937361/312500000) := imul_px (-324238649/1250000000) (-79937361/312500000) hp13 hc13 (by norm_num)
  have hi13 : (805527133/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (845192989/10000000000) := imul_nn (805527133/10000000000) (845192989/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1279303501/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1042424271/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35809726013/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7254891669/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp146 rp147 h1 h2
  have hx14 : (3047911/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061273/1048576) := imul_nn (3047911/1048576) (3061273/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2983/1024) (6681/1048576) (by norm_num) hx14
  have hc14 : (-4877245187/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9725426811/10000000000) := cos_encl2 _ (2983/1024) (isub (-4877245187/5000000000) (-9725426811/10000000000) (imul_py (-1948011489/2000000000) (-486992987/500000000) pt101.1 hd14.1 (by norm_num)) (imul_px (-14432929/10000000000) (14432929/10000000000) pt101.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2203128357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1163645927/5000000000) := sin_encl2 _ (2983/1024) (iadd (2203128357/10000000000) (1163645927/5000000000) (imul_nn (453037423/2000000000) (283154137/1250000000) pt101.2 hd14.1 (by norm_num)) (imul_nx (-31029379/5000000000) (31029379/5000000000) pt101.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-79806211/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1260036671/5000000000) := imul_px (-79806211/312500000) (-1260036671/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (570879319/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (304651233/5000000000) := imul_nn (570879319/10000000000) (304651233/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2556202877/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1151230471/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9095151333/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36883760811/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp148 rp149 h1 h2
  have hx15 : (390953/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (392663/131072) := imul_nn (390953/131072) (392663/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3061/1024) (855/131072) (by norm_num) hx15
  have hc15 : (-1236761663/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-493704289/500000000) := cos_encl2 _ (3061/1024) (isub (-1236761663/1250000000) (-493704289/500000000) (imul_py (-9884194689/10000000000) (-1976796879/2000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-1979723/2000000000) (1979723/2000000000) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (363238817/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (790969687/5000000000) := sin_encl2 _ (3061/1024) (iadd (363238817/2500000000) (790969687/5000000000) (imul_nn (758715589/5000000000) (189682933/1250000000) pt102.2 hd15.1 (by norm_num)) (imul_nx (-6447591/1000000000) (6447591/1000000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-500233067/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2469839189/10000000000) := imul_px (-500233067/2000000000) (-2469839189/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (4542909/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (399904449/10000000000) := imul_nn (4542909/125000000) (399904449/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7613571089/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7074761073/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9186009513/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1864183263/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp174 rp175 h1 h2
  have hx16 : (400283/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (402021/131072) := imul_nn (400283/131072) (402021/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1567/512) (869/131072) (by norm_num) hx16
  have hc16 : (-2493135823/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9961589411/10000000000) := cos_encl2 _ (1567/512) (isub (-2493135823/2500000000) (-9961589411/10000000000) (imul_py (-4983587941/5000000000) (-9966956821/10000000000) pt103.1 hd16.1 (by norm_num)) (imul_px (-536741/1000000000) (536741/1000000000) pt103.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (743471229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (875652657/10000000000) := sin_encl2 _ (1567/512) (iadd (743471229/10000000000) (875652657/10000000000) (imul_nn (404776523/5000000000) (20239271/250000000) pt103.2 hd16.1 (by norm_num)) (imul_nx (-66081817/10000000000) (66081817/10000000000) pt103.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2439714423/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2410779883/10000000000) := imul_px (-2439714423/10000000000) (-2410779883/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (179925653/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (107111213/5000000000) := imul_nn (179925653/10000000000) (107111213/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1256660689/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2371385239/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7384792741/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18748943843/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (2315805897/5000000000) (4948101463/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (5084256721/1250000000) (41482038253/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2439714423/625000000) (-2410779883/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (3135117397/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1964415397/2500000000) := iadd (3135117397/5000000000) (1964415397/2500000000) (iadd (22652832781/5000000000) (11607534929/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5560723549/5000000000) (-10448916209/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-4613997899/2500000000) (-1126829947/625000000) hM hI16 (by norm_num)
  have f3 := icmul (179925653/625000000) (107111213/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1740136619/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5128264939/10000000000) := isub (1740136619/5000000000) (5128264939/10000000000) (isub (3453916027/5000000000) (8007075387/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3135117397/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1740136619/5000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (65/128) (131/256) (177/160) (4104431/16777216) (3135117397/5000000000) (1740136619/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp150 rp151 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2518647863/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5067066567/10000000000) := imul_nn (2518647863/5000000000) (5067066567/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4836545673/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4866438047/10000000000) := imul_nn (4836545673/10000000000) (4866438047/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7518647863/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15067066567/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4836545673/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4866438047/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp152 rp153 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt90.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (493437267/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (502770569/2500000000) := imul_nn (493437267/2500000000) (502770569/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5310225699/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1335967713/2500000000) := imul_nn (5310225699/10000000000) (1335967713/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8505522397/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17078148843/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2536692843/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10210308899/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (91005527/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (215589323/10000000000) := imul_nn (91005527/5000000000) (215589323/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (611019771/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4916051523/10000000000) := imul_nn (611019771/1250000000) (4916051523/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2149131981/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8646869083/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (751746477/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7563180211/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp156 rp157 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt92.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt92.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-457465453/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-87538319/1000000000) := imul_px (-457465453/5000000000) (-87538319/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (66644501/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2149647599/5000000000) := imul_nn (66644501/156250000) (2149647599/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8139062471/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (513073593/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4825044401/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (971282781/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp158 rp159 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-799550977/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-311327983/2000000000) := imul_px (-799550977/5000000000) (-311327983/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (90958649/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3677529567/10000000000) := imul_nn (90958649/250000000) (3677529567/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3669755747/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14861715061/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5734630891/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23103185187/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp160 rp161 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt94.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1015212589/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-248257263/1250000000) := imul_px (-1015212589/5000000000) (-248257263/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1531547369/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3105508677/10000000000) := imul_nn (1531547369/5000000000) (3105508677/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1264859781/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12875656957/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13000809151/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3276086733/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp162 rp163 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-287493183/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-140989009/625000000) := imul_px (-287493183/1250000000) (-140989009/625000000) hp8 hc8 (by norm_num)
  have hi8 : (637826711/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1297447051/5000000000) := imul_nn (637826711/2500000000) (1297447051/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (5174326173/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10619832813/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14276462573/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14401793983/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-307714769/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-604464043/2500000000) := imul_px (-307714769/1250000000) (-604464043/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1050838419/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2146226207/10000000000) := imul_nn (1050838419/5000000000) (2146226207/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3943467097/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8201976641/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (119744539/39062500) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30949814173/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp166 rp167 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt97.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt97.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt97.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt97.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2550795151/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-627200221/2500000000) := imul_px (-2550795151/10000000000) (-627200221/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1707443719/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1751112657/10000000000) := imul_nn (1707443719/10000000000) (1751112657/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5336139043/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5693175757/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32362045703/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3270092683/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2588148651/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-79633157/312500000) := imul_px (-2588148651/10000000000) (-79633157/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1364041729/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1406312563/10000000000) := imul_nn (1364041729/10000000000) (1406312563/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (343498799/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3144914733/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4215760929/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34107239393/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp170 rp171 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt99.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-518135789/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1276464163/5000000000) := imul_px (-518135789/2000000000) (-1276464163/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (212448821/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1103037833/10000000000) := imul_nn (212448821/2000000000) (1103037833/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (157311447/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (591986407/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34788331537/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17605138613/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt100.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1284024719/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1266247103/5000000000) := imul_px (-1284024719/5000000000) (-1266247103/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (99687077/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (83676691/1000000000) := imul_nn (99687077/1250000000) (83676691/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2410737991/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1940507799/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35585828153/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4505880517/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp176 rp177 h1 h2
  have hx14 : (3047911/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061273/1048576) := imul_nn (3047911/1048576) (3061273/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2983/1024) (6681/1048576) (by norm_num) hx14
  have hc14 : (-4877245187/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9725426811/10000000000) := cos_encl2 _ (2983/1024) (isub (-4877245187/5000000000) (-9725426811/10000000000) (imul_py (-1948011489/2000000000) (-486992987/500000000) pt101.1 hd14.1 (by norm_num)) (imul_px (-14432929/10000000000) (14432929/10000000000) pt101.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2203128357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1163645927/5000000000) := sin_encl2 _ (2983/1024) (iadd (2203128357/10000000000) (1163645927/5000000000) (imul_nn (453037423/2000000000) (283154137/1250000000) pt101.2 hd14.1 (by norm_num)) (imul_nx (-31029379/5000000000) (31029379/5000000000) pt101.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1263803631/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1247114141/5000000000) := imul_px (-1263803631/5000000000) (-1247114141/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (113004913/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (150763381/2500000000) := imul_nn (113004913/2000000000) (150763381/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-4938345253/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4434736081/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18075426359/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1832504883/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2148075289/10000000000) (1205650697/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (39822423697/10000000000) (40544170537/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8846625417/2500000000) (-8729798987/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3291998659/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8036275983/10000000000) := iadd (3291998659/5000000000) (8036275983/10000000000) (iadd (20985249493/5000000000) (42955471931/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5463044437/10000000000) (-1221284741/2500000000) hT hS14 (by norm_num)
  have f2 := imul_py (-17895555499/10000000000) (-3502113857/2000000000) hM hI14 (by norm_num)
  have f3 := icmul (791034391/1000000000) (1055343667/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (450596939/1250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (40800581/80000000) := isub (450596939/1250000000) (40800581/80000000) (isub (752970303/625000000) (2602083307/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3291998659/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (450596939/1250000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (131/256) (33/64) (177/160) (4347353/16777216) (3291998659/5000000000) (450596939/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (141/128) with g2 | g2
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
    rcases le_total t (141/128) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (351/320) ≤ |s.im| → |s.im| ≤ (177/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c47
end EM

#print axioms EM.RB_T120_c47.zeta_ne_zero_rect
