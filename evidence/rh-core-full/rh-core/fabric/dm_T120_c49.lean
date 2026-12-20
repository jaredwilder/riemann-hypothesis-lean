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

namespace RB_T120_c49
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

theorem pt0 : ((7236508569/10000000000) ≤ Real.cos (195/256) ∧ Real.cos (195/256) ≤ (723650857/1000000000)) ∧ ((1725415597/2500000000) ≤ Real.sin (195/256) ∧ Real.sin (195/256) ≤ (6901662389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((355339079/1000000000) ≤ Real.cos (2473/2048) ∧ Real.cos (2473/2048) ≤ (3553390791/10000000000)) ∧ ((1869474941/2000000000) ≤ Real.sin (2473/2048) ∧ Real.sin (2473/2048) ≤ (4673687353/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((468533861/10000000000) ≤ Real.cos (3121/2048) ∧ Real.cos (3121/2048) ≤ (234266931/5000000000)) ∧ ((998901777/1000000000) ≤ Real.sin (3121/2048) ∧ Real.sin (3121/2048) ≤ (9989017771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1969506187/10000000000) ≤ Real.cos (3623/2048) ∧ Real.cos (3623/2048) ≤ (-984753093/5000000000)) ∧ ((612758381/625000000) ≤ Real.sin (3623/2048) ∧ Real.sin (3623/2048) ≤ (9804134097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-242770501/625000000) ≤ Real.cos (2017/1024) ∧ Real.cos (2017/1024) ≤ (-776865603/2000000000)) ∧ ((9214770527/10000000000) ≤ Real.sin (2017/1024) ∧ Real.sin (2017/1024) ≤ (287961579/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1076507667/2000000000) ≤ Real.cos (4381/2048) ∧ Real.cos (4381/2048) ≤ (-2691269167/5000000000)) ∧ ((8427827779/10000000000) ≤ Real.sin (4381/2048) ∧ Real.sin (4381/2048) ≤ (421391389/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3277513947/5000000000) ≤ Real.cos (4681/2048) ∧ Real.cos (4681/2048) ≤ (-6555027893/10000000000)) ∧ ((7551927523/10000000000) ≤ Real.sin (4681/2048) ∧ Real.sin (4681/2048) ≤ (1887981881/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3737341389/5000000000) ≤ Real.cos (2473/1024) ∧ Real.cos (2473/1024) ≤ (-7474682777/10000000000)) ∧ ((6642975039/10000000000) ≤ Real.sin (2473/1024) ∧ Real.sin (2473/1024) ≤ (20759297/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8194516747/10000000000) ≤ Real.cos (81/32) ∧ Real.cos (81/32) ≤ (-4097258373/5000000000)) ∧ ((2865741409/5000000000) ≤ Real.sin (81/32) ∧ Real.sin (81/32) ≤ (5731482819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4373813481/5000000000) ≤ Real.cos (2699/1024) ∧ Real.cos (2699/1024) ≤ (-8747626961/10000000000)) ∧ ((2422757857/5000000000) ≤ Real.sin (2699/1024) ∧ Real.sin (2699/1024) ≤ (969103143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4585310407/5000000000) ≤ Real.cos (2797/1024) ∧ Real.cos (2797/1024) ≤ (-9170620813/10000000000)) ∧ ((996861133/2500000000) ≤ Real.sin (2797/1024) ∧ Real.sin (2797/1024) ≤ (3987444533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4742615571/5000000000) ≤ Real.cos (2887/1024) ∧ Real.cos (2887/1024) ≤ (-9485231141/10000000000)) ∧ ((1583539563/5000000000) ≤ Real.sin (2887/1024) ∧ Real.sin (2887/1024) ≤ (3167079127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9711680679/10000000000) ≤ Real.cos (5941/2048) ∧ Real.cos (5941/2048) ≤ (-4855840339/5000000000)) ∧ ((2383958557/10000000000) ≤ Real.sin (5941/2048) ∧ Real.sin (5941/2048) ≤ (1191979279/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4932067011/5000000000) ≤ Real.cos (381/128) ∧ Real.cos (381/128) ≤ (-9864134021/10000000000)) ∧ ((1642820749/10000000000) ≤ Real.sin (381/128) ∧ Real.sin (381/128) ≤ (6571283/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1999252853/2000000000) ≤ Real.cos (3189/1024) ∧ Real.cos (3189/1024) ≤ (-1249533033/1250000000)) ∧ ((273314371/10000000000) ≤ Real.sin (3189/1024) ∧ Real.sin (3189/1024) ≤ (68328593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((7212876679/10000000000) ≤ Real.cos (1567/2048) ∧ Real.cos (1567/2048) ≤ (180321917/250000000)) ∧ ((1385271237/2000000000) ≤ Real.sin (1567/2048) ∧ Real.sin (1567/2048) ≤ (3463178093/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((3503134151/10000000000) ≤ Real.cos (621/512) ∧ Real.cos (621/512) ≤ (437891769/1250000000)) ∧ ((9366325379/10000000000) ≤ Real.sin (621/512) ∧ Real.sin (621/512) ≤ (468316269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((405117997/10000000000) ≤ Real.cos (1567/1024) ∧ Real.cos (1567/1024) ≤ (202558999/5000000000)) ∧ ((49958953/50000000) ≤ Real.sin (1567/1024) ∧ Real.sin (1567/1024) ≤ (9991790601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2046040101/10000000000) ≤ Real.cos (3639/2048) ∧ Real.cos (3639/2048) ≤ (-20460401/100000000)) ∧ ((305889009/312500000) ≤ Real.sin (3639/2048) ∧ Real.sin (3639/2048) ≤ (9788448289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-3960683111/10000000000) ≤ Real.cos (4051/2048) ∧ Real.cos (4051/2048) ≤ (-396068311/1000000000)) ∧ ((9182210479/10000000000) ≤ Real.sin (4051/2048) ∧ Real.sin (4051/2048) ≤ (114777631/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-828557931/1250000000) ≤ Real.cos (4701/2048) ∧ Real.cos (4701/2048) ≤ (-6628463447/10000000000)) ∧ ((1497510899/2000000000) ≤ Real.sin (4701/2048) ∧ Real.sin (4701/2048) ≤ (116993039/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7542405077/10000000000) ≤ Real.cos (4967/2048) ∧ Real.cos (4967/2048) ≤ (-1885601269/2500000000)) ∧ ((6565982459/10000000000) ≤ Real.sin (4967/2048) ∧ Real.sin (4967/2048) ≤ (328299123/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8255611429/10000000000) ≤ Real.cos (2603/1024) ∧ Real.cos (2603/1024) ≤ (-2063902857/2500000000)) ∧ ((5643126787/10000000000) ≤ Real.sin (2603/1024) ∧ Real.sin (2603/1024) ≤ (1410781697/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-2200372899/2500000000) ≤ Real.cos (5421/2048) ∧ Real.cos (5421/2048) ≤ (-1760298319/2000000000)) ∧ ((949394453/2000000000) ≤ Real.sin (5421/2048) ∧ Real.sin (5421/2048) ≤ (2373486133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9216717921/10000000000) ≤ Real.cos (2809/1024) ∧ Real.cos (2809/1024) ≤ (-57604487/62500000)) ∧ ((1939852493/5000000000) ≤ Real.sin (2809/1024) ∧ Real.sin (2809/1024) ≤ (3879704987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-238079603/250000000) ≤ Real.cos (5799/2048) ∧ Real.cos (5799/2048) ≤ (-9523184119/10000000000)) ∧ ((1525529763/5000000000) ≤ Real.sin (5799/2048) ∧ Real.sin (5799/2048) ≤ (3051059527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-1948011489/2000000000) ≤ Real.cos (2983/1024) ∧ Real.cos (2983/1024) ≤ (-2435014361/2500000000)) ∧ ((453046619/2000000000) ≤ Real.sin (2983/1024) ∧ Real.sin (2983/1024) ≤ (283154137/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1256437157/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2535341059/5000000000) := imul_nn (1256437157/2500000000) (2535341059/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (958473411/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (967377663/2000000000) := imul_nn (958473411/2000000000) (967377663/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3756437157/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7535341059/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (958473411/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (967377663/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1985343543/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2030806241/10000000000) := imul_nn (1985343543/10000000000) (2030806241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2627081911/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5310249339/10000000000) := imul_nn (2627081911/5000000000) (5310249339/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17011092171/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17101488359/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10046530877/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5073568827/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (210652111/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (61386729/2500000000) := imul_nn (210652111/10000000000) (61386729/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4834054101/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (488825293/1000000000) := imul_nn (4834054101/10000000000) (488825293/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (8610872141/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (693881411/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7440292489/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1879423823/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-109424291/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-415953053/5000000000) := imul_px (-109424291/1250000000) (-415953053/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2109465433/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (133717763/312500000) := imul_nn (2109465433/5000000000) (133717763/312500000) hp5 hs5 (by norm_num)
  have hS5 : (8173174977/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16515129169/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4774878961/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19314359/10000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1558052487/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1504702243/10000000000) := imul_px (-1558052487/10000000000) (-1504702243/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3600493649/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3664827417/10000000000) := imul_nn (3600493649/10000000000) (3664827417/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14788297467/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7505213463/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22700009493/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22979186417/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-497033279/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1929257769/10000000000) := imul_px (-497033279/2500000000) (-1929257769/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (303415403/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (774845497/2500000000) := imul_nn (303415403/1000000000) (774845497/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (12800164351/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13081169157/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25734163523/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5215713681/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2256362219/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2194590807/10000000000) := imul_px (-2256362219/10000000000) (-2194590807/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (316494153/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1297924573/5000000000) := imul_nn (316494153/1250000000) (1297924573/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2635950533/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (217731567/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28266116747/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28674417551/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1209451587/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-588807653/2500000000) := imul_px (-1209451587/5000000000) (-588807653/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (261313451/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1076227223/5000000000) := imul_nn (261313451/1250000000) (1076227223/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4062449479/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4265673869/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6071324871/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30826871997/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-100382297/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2445533103/10000000000) := imul_px (-100382297/400000000) (-2445533103/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1703450247/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1762411417/10000000000) := imul_nn (1703450247/10000000000) (1762411417/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5615341533/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1217162927/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16030037301/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16294641707/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2548525369/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2485467411/10000000000) := imul_px (-2548525369/10000000000) (-2485467411/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1366925179/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (710853719/5000000000) := imul_nn (1366925179/10000000000) (710853719/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (766704041/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (450043403/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33426999781/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8502747713/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2552975541/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2491172381/10000000000) := imul_px (-2552975541/10000000000) (-2491172381/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1071358537/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (280525229/2500000000) := imul_nn (1071358537/10000000000) (280525229/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (513840623/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1109174843/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17249179159/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4391636471/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-101301807/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2472133591/10000000000) := imul_px (-101301807/400000000) (-2472133591/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (811971501/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (429671199/5000000000) := imul_nn (811971501/10000000000) (429671199/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-252338069/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-340739687/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35310329819/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17996217083/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1517641/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1524151/524288) := imul_nn (1517641/524288) (1524151/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5941/2048) (3255/524288) (by norm_num) hx14
  have hc14 : (-1945296259/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-303021653/312500000) := cos_encl2 _ (5941/2048) (isub (-1945296259/2000000000) (-303021653/312500000) (imul_py (-9711680679/10000000000) (-1213936689/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1850077/1250000000) (1850077/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2323618421/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2444252749/10000000000) := sin_encl2 _ (5941/2048) (iadd (2323618421/10000000000) (2444252749/10000000000) (imul_nn (595978153/2500000000) (1191979279/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-60294191/10000000000) (60294191/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2494501619/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2436110573/10000000000) := imul_px (-2494501619/10000000000) (-2436110573/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (18242661/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (31343259/500000000) := imul_nn (18242661/312500000) (31343259/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-4513206171/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3799069321/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35894094971/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18309649673/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3114311/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3127993/1048576) := imul_nn (3114311/1048576) (3127993/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (381/128) (6841/1048576) (by norm_num) hx15
  have hc15 : (-4937425963/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9853206189/10000000000) := cos_encl2 _ (381/128) (isub (-4937425963/5000000000) (-9853206189/10000000000) (imul_py (-4932067011/5000000000) (-9863924093/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-669869/625000000) (669869/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1578431327/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1707175209/10000000000) := sin_encl2 _ (381/128) (iadd (1578431327/10000000000) (1707175209/10000000000) (imul_nn (821392893/5000000000) (6571283/40000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64354459/10000000000) (64354459/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-488808589/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2387630109/10000000000) := imul_px (-488808589/2000000000) (-2387630109/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (382485669/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (21126441/500000000) := imul_nn (382485669/10000000000) (21126441/500000000) hp15 hs15 (by norm_num)
  have hS15 : (-1739312279/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-618669943/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (226728629/62500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18520914083/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3188911/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3202897/1048576) := imul_nn (3188911/1048576) (3202897/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3121/1024) (6993/1048576) (by norm_num) hx16
  have hc16 : (-9962337689/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1989926263/2000000000) := cos_encl2 _ (3121/1024) (isub (-9962337689/10000000000) (-1989926263/2000000000) (imul_py (-1991219041/2000000000) (-9955873799/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1560621/2500000000) (1560621/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (217405039/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1002436257/10000000000) := sin_encl2 _ (3121/1024) (iadd (217405039/2500000000) (1002436257/10000000000) (imul_nn (468008899/5000000000) (187207723/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-33198821/5000000000) (33198821/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-476998687/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1165454099/5000000000) := imul_px (-476998687/2000000000) (-1165454099/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (203726619/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (119992113/5000000000) := imul_nn (203726619/10000000000) (119992113/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-9342242551/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2129401907/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36480307259/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4660226549/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1629253/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1636283/524288) := imul_nn (1629253/524288) (1636283/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3189/1024) (3515/524288) (by norm_num) hx17
  have hc17 : (-1999619331/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9994207217/10000000000) := cos_encl2 _ (3189/1024) (isub (-1999619331/2000000000) (-9994207217/10000000000) (imul_py (-1999252853/2000000000) (-9996039607/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-183239/1000000000) (183239/1000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (206289969/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (340332631/10000000000) := sin_encl2 _ (3189/1024) (iadd (206289969/10000000000) (340332631/10000000000) (imul_nn (68327057/2500000000) (68328593/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-67018259/10000000000) (67018259/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-72496553/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-453643717/2000000000) := imul_px (-72496553/312500000) (-453643717/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (23409097/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (78968447/10000000000) := imul_nn (23409097/5000000000) (78968447/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-11662132247/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-10785826213/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (36527125453/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37360780839/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (321257519/625000000) (1412211327/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (40065690731/10000000000) (41155235143/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1232441401/312500000) (-7711943189/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5767686203/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (4122182253/5000000000) := iadd (5767686203/10000000000) (4122182253/5000000000) (iadd (9041162207/2000000000) (46804080451/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6423283777/5000000000) (-11830703127/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-18096628219/10000000000) (-17407458223/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (397954649/5000000000) (1342463599/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (321842707/1000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2735007897/5000000000) := isub (321842707/1000000000) (2735007897/5000000000) (isub (4560890669/10000000000) (1566481273/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5767686203/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (321842707/1000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (33/64) (67/128) (141/128) (1946435/8388608) (5767686203/10000000000) (321842707/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5023674777/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5053365569/10000000000) := imul_nn (5023674777/10000000000) (5053365569/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4823467557/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (303329971/625000000) := imul_nn (4823467557/10000000000) (303329971/625000000) hp2 hs2 (by norm_num)
  have hS2 : (15023674777/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15053365569/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4823467557/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (303329971/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1965296841/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (125154391/625000000) := imul_nn (1965296841/10000000000) (125154391/625000000) hp3 hc3 (by norm_num)
  have hi3 : (528748561/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1064197379/2000000000) := imul_nn (528748561/1000000000) (1064197379/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8494485809/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (682233433/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10110953167/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10174266431/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (181028079/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8577001/400000000) := imul_nn (181028079/10000000000) (8577001/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4861759027/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4889502187/10000000000) := imul_nn (4861759027/10000000000) (4889502187/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17169999697/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (345405217/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7486356097/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7531884309/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-909196881/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-869896991/10000000000) := imul_px (-909196881/10000000000) (-869896991/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2119258457/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4272350799/10000000000) := imul_nn (2119258457/5000000000) (4272350799/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (63518761/39062500) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16400363859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4802807277/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19336119417/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1587948937/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-193222873/1250000000) := imul_px (-1587948937/10000000000) (-193222873/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (451621247/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3651880453/10000000000) := imul_nn (451621247/1250000000) (3651880453/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14672853879/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (118836647/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5706049771/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2298799987/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1007525069/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-985509441/5000000000) := imul_px (-1007525069/5000000000) (-985509441/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1519949883/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1540996377/5000000000) := imul_nn (1519949883/5000000000) (1540996377/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (12657803741/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12883561993/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (517281977/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1629374539/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2281339209/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-279696809/1250000000) := imul_px (-2281339209/10000000000) (-279696809/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (253066671/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (321737719/1250000000) := imul_nn (253066671/1000000000) (321737719/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (2594116133/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10645987521/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (709869139/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3580486797/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-122033989/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2397192601/10000000000) := imul_px (-122033989/500000000) (-2397192601/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (208371541/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (33248189/156250000) := imul_nn (208371541/1000000000) (33248189/156250000) hp9 hs9 (by norm_num)
  have hS9 : (495986547/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (206219873/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3047848097/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3846472309/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt72.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2527954871/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2486336581/10000000000) := imul_px (-2527954871/10000000000) (-2486336581/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (105759683/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (867716439/5000000000) := imul_nn (105759683/625000000) (867716439/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5407829881/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5762458339/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16085317949/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (650144227/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2564019253/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-504900643/2000000000) := imul_px (-2564019253/10000000000) (-504900643/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1351324569/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1393201463/10000000000) := imul_nn (1351324569/10000000000) (1393201463/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (710952657/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (809488781/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33521960467/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33900412813/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1282826841/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-101130709/400000000) := imul_px (-1282826841/5000000000) (-101130709/400000000) hp12 hc12 (by norm_num)
  have hi12 : (1051983113/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (17068481/156250000) := imul_nn (1051983113/10000000000) (17068481/156250000) hp12 hs12 (by norm_num)
  have hS12 : (139078473/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (709687399/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1728697179/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34992795597/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt81.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-254244789/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2507247221/10000000000) := imul_px (-254244789/1000000000) (-2507247221/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (789546199/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (165684993/2000000000) := imul_nn (789546199/10000000000) (165684993/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-17689773/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-898779911/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35363489779/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17910610281/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (21591783/250000000) (548382963/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (38955094209/10000000000) (39627225247/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-3305182257/1000000000) (-32594213873/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6766942959/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (81297773/100000000) := iadd (6766942959/10000000000) (81297773/100000000) (iadd (39818765529/10000000000) (40723991173/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2504871857/10000000000) (-1980124491/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1735090371/1000000000) (-16991051729/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (10264100587/10000000000) (2153904909/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3716655327/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (638334829/1250000000) := isub (3716655327/10000000000) (638334829/1250000000) (isub (452693121/312500000) (15370779219/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6766942959/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3716655327/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (33/64) (133/256) (177/160) (2235183/8388608) (6766942959/10000000000) (3716655327/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1252522793/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5039701173/10000000000) := imul_nn (1252522793/2500000000) (5039701173/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (300651581/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (302509761/625000000) := imul_nn (300651581/625000000) (302509761/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3752522793/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15039701173/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (300651581/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (302509761/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1956881099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1993895041/10000000000) := imul_nn (1956881099/10000000000) (1993895041/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2632421839/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1059640147/2000000000) := imul_nn (2632421839/5000000000) (1059640147/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16966972271/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8516798107/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5037634487/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10138356911/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (90025213/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (42653399/2000000000) := imul_nn (90025213/5000000000) (42653399/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (12088757/25000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (972619161/2000000000) := imul_nn (12088757/25000000) (972619161/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17147022697/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17246863209/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7455385887/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3750363179/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-903498769/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-864445249/10000000000) := imul_px (-903498769/10000000000) (-864445249/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2105976827/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4245575153/10000000000) := imul_nn (2105976827/5000000000) (4245575153/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2030440491/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (409560449/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4780681357/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19247027869/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1576873647/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-767500773/5000000000) := imul_px (-1576873647/10000000000) (-767500773/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3587770441/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (362641009/1000000000) := imul_nn (3587770441/10000000000) (362641009/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (14666650281/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7423708207/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22710495869/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22873437959/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1999791389/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-195609331/1000000000) := imul_px (-1999791389/10000000000) (-195609331/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (754220019/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1529327349/5000000000) := imul_nn (754220019/2500000000) (1529327349/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3166714723/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (402853847/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5145475189/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25932092657/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-452576627/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2219472909/10000000000) := imul_px (-452576627/2000000000) (-2219472909/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1255097043/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1276539421/5000000000) := imul_nn (1255097043/5000000000) (1276539421/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10403975757/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2134370039/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28237570031/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28485171499/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-604955293/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-594176443/2500000000) := imul_px (-604955293/2500000000) (-594176443/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (516476903/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (263712339/1250000000) := imul_nn (516476903/2500000000) (263712339/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1596830917/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8295144423/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30303477643/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30594870211/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt72.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1252659541/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1971259/8000000) := imul_px (-1252659541/5000000000) (-1971259/8000000) hp10 hc10 (by norm_num)
  have hi10 : (838501627/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (859946741/5000000000) := imul_nn (838501627/5000000000) (859946741/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5478835503/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5831070673/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31980480897/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32314763693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-317514319/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1250483577/5000000000) := imul_px (-317514319/1250000000) (-1250483577/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1338726107/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (172526557/1250000000) := imul_nn (1338726107/10000000000) (172526557/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2938720951/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3330103519/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8329801751/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33694976149/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-508174037/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-5007691/20000000) := imul_px (-508174037/2000000000) (-5007691/20000000) hp12 hc12 (by norm_num)
  have hi12 : (1041821307/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1081830671/10000000000) := imul_nn (1041821307/10000000000) (1081830671/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (198925383/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (826258019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34361028311/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1738840341/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-198495579/5000000000) (-37920151/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (4731352531/1250000000) (7694368509/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1524522111/500000000) (-15023073/5000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (696338687/1000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (823609579/1000000000) := iadd (696338687/1000000000) (823609579/1000000000) (iadd (3745382909/1000000000) (3828224179/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (109564371/2500000000) (457023967/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-8354584451/5000000000) (-8187588777/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (3125463921/2500000000) (3245492013/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1915733493/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (20005317/39062500) := isub (1915733493/5000000000) (20005317/39062500) (isub (8406717519/5000000000) (4405804209/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (696338687/1000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1915733493/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (133/256) (67/128) (177/160) (4613725/16777216) (696338687/1000000000) (1915733493/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (351/320) ≤ t) (h4 : t ≤ (141/128)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (351/320) ≤ t ∧ t ≤ (141/128) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2 : (796805/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (800635/1048576) := imul_nn (796805/1048576) (800635/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (195/256) (1915/1048576) (by norm_num) hx2
  have hc2 : (902986511/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3624556491/5000000000) := cos_encl2 _ (195/256) (isub (902986511/1250000000) (3624556491/5000000000) (imul_nn (14472993/20000000) (723650857/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3151103/2500000000) (3151103/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6888434941/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3457439163/5000000000) := sin_encl2 _ (195/256) (iadd (6888434941/10000000000) (3457439163/5000000000) (imul_nn (3450825439/5000000000) (6901662389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-13215937/10000000000) (13215937/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4998606743/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5043297269/10000000000) := imul_nn (4998606743/10000000000) (5043297269/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4766485563/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2405383049/5000000000) := imul_nn (4766485563/10000000000) (2405383049/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14998606743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15043297269/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4766485563/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2405383049/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp108 rp109 h1 h2
  have hx3 : (1263375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1268977/1048576) := imul_nn (1263375/1048576) (1268977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2473/2048) (2801/1048576) (by norm_num) hx3
  have hc3 : (1764204507/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3578359889/10000000000) := cos_encl2 _ (2473/2048) (isub (1764204507/5000000000) (3578359889/10000000000) (imul_nn (55521533/156250000) (3553390791/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12484549/5000000000) (12484549/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9337849389/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (584804167/625000000) := sin_encl2 _ (2473/2048) (iadd (9337849389/10000000000) (584804167/625000000) (imul_nn (1869468271/2000000000) (4673687353/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4745983/5000000000) (4745983/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (984188199/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1006725331/5000000000) := imul_nn (984188199/5000000000) (1006725331/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5209260683/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (263243357/500000000) := imul_nn (5209260683/10000000000) (263243357/500000000) hp3 hs3 (by norm_num)
  have hS3 : (16966983141/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17056747931/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4987873123/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5037816619/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp110 rp111 h1 h2
  have hx4 : (1594455/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1601449/1048576) := imul_nn (1594455/1048576) (1601449/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3121/2048) (3497/1048576) (by norm_num) hx4
  have hc4 : (435217889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (125461807/2500000000) := cos_encl2 _ (3121/2048) (isub (435217889/10000000000) (125461807/2500000000) (imul_nn (93706251/2000000000) (234266931/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16656683/5000000000) (16656683/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4993699829/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497645083/2500000000) := sin_encl2 _ (3121/2048) (iadd (4993699829/5000000000) (2497645083/2500000000) (imul_nn (9988962219/10000000000) (9989017771/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562561/10000000000) (1562561/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (208382973/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6072547/250000000) := imul_nn (208382973/10000000000) (6072547/250000000) hp4 hc4 (by norm_num)
  have hi4 : (2390990913/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2417798287/5000000000) := imul_nn (2390990913/5000000000) (2417798287/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8587683057/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17299649811/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1844716009/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3727807453/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp112 rp113 h1 h2
  have hx5 : (1850935/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1859017/1048576) := imul_nn (1850935/1048576) (1859017/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3623/2048) (4041/1048576) (by norm_num) hx5
  have hc5 : (-2007289339/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241463551/1250000000) := cos_encl2 _ (3623/2048) (isub (-2007289339/10000000000) (-241463551/1250000000) (imul_py (-1969506187/10000000000) (-49237289/250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2361447/625000000) (2361447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2449117803/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (613232761/625000000) := sin_encl2 _ (3623/2048) (iadd (2449117803/2500000000) (613232761/625000000) (imul_nn (9804061291/10000000000) (9804134097/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-7590079/10000000000) (7590079/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-172891251/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-51344461/625000000) := imul_px (-172891251/2000000000) (-51344461/625000000) hp5 hc5 (by norm_num)
  have hi5 : (4166215003/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2112751303/5000000000) := imul_nn (4166215003/10000000000) (2112751303/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16310909859/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3295627687/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (756957723/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9568366209/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp114 rp115 h1 h2
  have hx6 : (515201/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (517503/262144) := imul_nn (515201/262144) (517503/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2017/1024) (1151/262144) (by norm_num) hx6
  have hc6 : (-1962393731/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3843831127/10000000000) := cos_encl2 _ (2017/1024) (isub (-1962393731/5000000000) (-3843831127/10000000000) (imul_py (-242770501/625000000) (-3884290573/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-20229723/5000000000) (20229723/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (57485167/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1153978189/1250000000) := sin_encl2 _ (2017/1024) (iadd (57485167/62500000) (1153978189/1250000000) (imul_nn (1151835213/1250000000) (287961579/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2131873/1250000000) (2131873/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1536394499/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1483786087/10000000000) := imul_px (-1536394499/10000000000) (-1483786087/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (887611221/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1806941913/5000000000) := imul_nn (887611221/2500000000) (1806941913/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (92340721/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3748588087/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22474387959/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5687654061/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp116 rp117 h1 h2
  have hx7 : (2238101/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2248043/1048576) := imul_nn (2238101/1048576) (2248043/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4381/2048) (4971/1048576) (by norm_num) hx7
  have hc7 : (-1084498453/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5342523919/10000000000) := cos_encl2 _ (4381/2048) (isub (-1084498453/2000000000) (-5342523919/10000000000) (imul_py (-1076507667/2000000000) (-5382477849/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-3995393/1000000000) (3995393/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1050276999/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8453344861/10000000000) := sin_encl2 _ (4381/2048) (iadd (1050276999/1250000000) (8453344861/10000000000) (imul_nn (8427733073/10000000000) (421391389/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-25517081/10000000000) (25517081/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1958137039/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1900150193/10000000000) := imul_px (-1958137039/10000000000) (-1900150193/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (298837639/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3052619877/10000000000) := imul_nn (298837639/1000000000) (3052619877/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12816378321/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2618840431/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25462764349/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25803236121/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8 : (2391439/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2401905/1048576) := imul_nn (2391439/1048576) (2401905/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4681/2048) (5233/1048576) (by norm_num) hx8
  have hc8 : (-824089547/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6517257781/10000000000) := cos_encl2 _ (4681/2048) (isub (-824089547/1250000000) (-6517257781/10000000000) (imul_py (-3277513947/5000000000) (-6554946263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-18844241/5000000000) (18844241/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3759560051/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7584640901/10000000000) := sin_encl2 _ (4681/2048) (iadd (3759560051/5000000000) (7584640901/10000000000) (imul_nn (7551833479/10000000000) (1887981881/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32713377/10000000000) (32713377/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1110001173/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2159226291/10000000000) := imul_px (-1110001173/5000000000) (-2159226291/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (622788079/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (638504663/2500000000) := imul_nn (622788079/2500000000) (638504663/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (423855039/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1366871983/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5590783333/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28357254773/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9 : (2526751/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2537953/1048576) := imul_nn (2526751/1048576) (2537953/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2473/1024) (5601/1048576) (by norm_num) hx9
  have hc9 : (-1877541607/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7439092493/10000000000) := cos_encl2 _ (2473/1024) (isub (-1877541607/2500000000) (-7439092493/10000000000) (imul_py (-3737341389/5000000000) (-7474576143/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-709673/200000000) (709673/200000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1650738507/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3341450641/5000000000) := sin_encl2 _ (2473/1024) (iadd (1650738507/2500000000) (3341450641/5000000000) (imul_nn (664288027/1000000000) (20759297/31250000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-19963121/5000000000) (19963121/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-148608437/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1157572981/5000000000) := imul_px (-148608437/625000000) (-1157572981/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2054928389/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2115821051/10000000000) := imul_nn (2054928389/10000000000) (2115821051/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8218640983/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4309914951/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15004422527/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1904567239/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp122 rp123 h1 h2
  have hx10 : (2648333/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2660083/1048576) := imul_nn (2648333/1048576) (2660083/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (81/32) (5875/1048576) (by norm_num) hx10
  have hc10 : (-8226629309/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8162275563/10000000000) := cos_encl2 _ (81/32) (isub (-8226629309/10000000000) (-8162275563/10000000000) (imul_py (-8194516747/10000000000) (-13111021/16000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16056281/5000000000) (16056281/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2842740159/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2888697679/5000000000) := sin_encl2 _ (81/32) (iadd (2842740159/5000000000) (2888697679/5000000000) (imul_nn (5731392857/10000000000) (5731482819/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-45912539/10000000000) (45912539/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2464816847/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1200966789/5000000000) := imul_px (-2464816847/10000000000) (-1200966789/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (334616149/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (346198203/2000000000) := imul_nn (334616149/2000000000) (346198203/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (719228017/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1554474081/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31681925799/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32204066839/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11 : (1378905/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1384871/524288) := imul_nn (1378905/524288) (1384871/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2699/1024) (2983/524288) (by norm_num) hx11
  have hc11 : (-877519611/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-136248691/156250000) := cos_encl2 _ (2699/1024) (isub (-877519611/1000000000) (-136248691/156250000) (imul_py (-4373813481/5000000000) (-2186871343/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6892287/2500000000) (6892287/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2397833301/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4895286397/10000000000) := sin_encl2 _ (2699/1024) (iadd (2397833301/5000000000) (4895286397/10000000000) (imul_nn (1211359321/2500000000) (969103143/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-24885341/5000000000) (24885341/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2501226641/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2439339299/10000000000) := imul_px (-2501226641/10000000000) (-2439339299/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (670778119/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1395321609/10000000000) := imul_nn (670778119/5000000000) (1395321609/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (650519499/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (151142281/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33023482037/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1049980889/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12 : (2858009/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2870247/1048576) := imul_nn (2858009/1048576) (2870247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2797/1024) (6119/1048576) (by norm_num) hx12
  have hc12 : (-9193889679/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4573597901/5000000000) := cos_encl2 _ (2797/1024) (isub (-9193889679/10000000000) (-4573597901/5000000000) (imul_py (-4585310407/5000000000) (-9170464667/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-4653773/2000000000) (4653773/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (491732647/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (808191999/2000000000) := sin_encl2 _ (2797/1024) (iadd (491732647/1250000000) (808191999/2000000000) (imul_nn (1993688319/5000000000) (3987444533/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-26757731/5000000000) (26757731/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2503891861/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-152704803/625000000) := imul_px (-2503891861/10000000000) (-152704803/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1050760489/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (34391479/312500000) := imul_nn (1050760489/10000000000) (34391479/312500000) hp12 hs12 (by norm_num)
  have hS12 : (374352817/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1335280177/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17037121263/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (67773273/19531250) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp128 rp129 h1 h2
  have hx13 : (1474937/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1481351/524288) := imul_nn (1474937/524288) (1481351/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2887/1024) (3207/524288) (by norm_num) hx13
  have hc13 : (-1900920749/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9465681087/10000000000) := cos_encl2 _ (2887/1024) (isub (-1900920749/2000000000) (-9465681087/10000000000) (imul_py (-4742615571/5000000000) (-948505369/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19372603/10000000000) (19372603/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1554499989/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129003961/400000000) := sin_encl2 _ (2887/1024) (iadd (1554499989/5000000000) (129003961/400000000) (imul_nn (791754969/2500000000) (3167079127/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29009949/5000000000) (29009949/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-124115089/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1211544187/5000000000) := imul_px (-124115089/500000000) (-1211544187/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (159172523/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (421146913/5000000000) := imul_nn (159172523/2000000000) (421146913/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-866798073/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1087808197/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34870105141/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17771104801/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (127477523/2500000000) (413083457/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (2390509161/625000000) (7830393053/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1613496157/500000000) (-15750074431/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (811016691/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8477983317/10000000000) := iadd (811016691/1250000000) (8477983317/10000000000) (iadd (9689514167/2500000000) (39978132179/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-381932901/2000000000) (-74574351/625000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2117260533/1250000000) (-2043170223/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (2069242799/2000000000) (5474909869/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3485877541/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5398680653/10000000000) := isub (3485877541/10000000000) (5398680653/10000000000) (isub (14435697279/10000000000) (1968111831/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (811016691/1250000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3485877541/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (67/128) (17/32) (141/128) (2190839/8388608) (811016691/1250000000) (3485877541/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (141/128) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (141/128) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2 : (400283/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (400283/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1567/2048) (869/524288) (by norm_num) hx2
  have hc2 : (112521663/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7224357019/10000000000) := cos_encl2 _ (1567/2048) (isub (112521663/156250000) (7224357019/10000000000) (imul_nn (7212866771/10000000000) (180321917/250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-11480339/10000000000) (11480339/10000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1728597857/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1734577857/2500000000) := sin_encl2 _ (1567/2048) (iadd (1728597857/2500000000) (1734577857/2500000000) (imul_nn (692634667/1000000000) (3463178093/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-5977621/5000000000) (5977621/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4983033847/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7853241/15625000) := imul_nn (4983033847/10000000000) (7853241/15625000) hp2 hc2 (by norm_num)
  have hi2 : (4784446279/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1206767199/2500000000) := imul_nn (4784446279/10000000000) (1206767199/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14983033847/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (23478241/15625000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4784446279/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1206767199/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp108 rp109 h1 h2
  have hx3 : (79311/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79665/65536) := imul_nn (79311/65536) (79665/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (621/512) (177/65536) (by norm_num) hx3
  have hc3 : (3477824749/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3528430777/10000000000) := cos_encl2 _ (621/512) (isub (3477824749/10000000000) (3528430777/10000000000) (imul_nn (1751560687/5000000000) (437891769/1250000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-202373/80000000) (202373/80000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9356829933/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1875157333/2000000000) := sin_encl2 _ (621/512) (iadd (9356829933/10000000000) (1875157333/2000000000) (imul_nn (4683145609/5000000000) (468316269/500000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-1892257/2000000000) (1892257/2000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4850393/25000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1985356841/10000000000) := imul_nn (4850393/25000000) (1985356841/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2609924633/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5275512931/10000000000) := imul_nn (2609924633/5000000000) (5275512931/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16923191047/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17011431081/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2000859109/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10102581727/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp110 rp111 h1 h2
  have hx4 : (400283/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (400283/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1567/1024) (869/262144) (by norm_num) hx4
  have hc4 : (74398653/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (54780063/1250000000) := cos_encl2 _ (1567/1024) (isub (74398653/2000000000) (54780063/1250000000) (imul_nn (405115771/10000000000) (202558999/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-16561253/5000000000) (16561253/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1248799093/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2498283389/2500000000) := sin_encl2 _ (1567/1024) (iadd (1248799093/1250000000) (2498283389/2500000000) (imul_nn (9991735699/10000000000) (9991790601/10000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-268591/2000000000) (268591/2000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (178110929/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (106057617/5000000000) := imul_nn (178110929/10000000000) (106057617/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (119585373/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (38694659/80000000) := imul_nn (119585373/250000000) (38694659/80000000) hp4 hs4 (by norm_num)
  have hS4 : (2137662747/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3444709263/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2957542093/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7469707051/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp112 rp113 h1 h2
  have hx5 : (232377/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (233415/131072) := imul_nn (232377/131072) (233415/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3639/2048) (519/131072) (by norm_num) hx5
  have hc5 : (-2084798987/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1003632587/5000000000) := cos_encl2 _ (3639/2048) (isub (-2084798987/10000000000) (-1003632587/5000000000) (imul_py (-2046040101/10000000000) (-102301203/500000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-19379443/5000000000) (19379443/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9780269937/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (612284369/625000000) := sin_encl2 _ (3639/2048) (iadd (9780269937/10000000000) (612284369/625000000) (imul_nn (305886611/312500000) (9788448289/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-1620323/2000000000) (1620323/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-179567289/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-42682197/500000000) := imul_px (-179567289/2000000000) (-42682197/500000000) hp5 hc5 (by norm_num)
  have hi5 : (1039831243/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1054741919/2500000000) := imul_nn (1039831243/2500000000) (1054741919/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (16203465531/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (130959219/80000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18947035437/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9579190889/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp114 rp115 h1 h2
  have hx6 : (2069611/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2078613/1048576) := imul_nn (2069611/1048576) (2078613/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4051/2048) (4501/1048576) (by norm_num) hx6
  have hc6 : (-4000097641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3921232091/10000000000) := cos_encl2 _ (4051/2048) (isub (-4000097641/10000000000) (-3921232091/10000000000) (imul_py (-3960683111/10000000000) (-3960646621/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-3941453/1000000000) (3941453/1000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9165124699/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4599605833/5000000000) := sin_encl2 _ (4051/2048) (iadd (9165124699/10000000000) (4599605833/5000000000) (imul_nn (1836425177/2000000000) (114777631/125000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-8500593/5000000000) (8500593/5000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-195734421/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1513664213/10000000000) := imul_px (-195734421/1250000000) (-1513664213/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (707579707/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3601116833/10000000000) := imul_nn (707579707/2000000000) (3601116833/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14637590163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7428119081/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5621233493/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22759498611/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp116 rp117 h1 h2
  have hx7 : (2247345/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2257231/1048576) := imul_nn (2247345/1048576) (2257231/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4399/2048) (4943/1048576) (by norm_num) hx7
  have hc7 : (-5495906537/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-677104653/1250000000) := cos_encl2 _ (4399/2048) (isub (-5495906537/10000000000) (-677104653/1250000000) (imul_py (-2728201097/5000000000) (-5456341567/10000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-39504343/10000000000) (39504343/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (33417523/40000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8405916957/10000000000) := sin_encl2 _ (4399/2048) (iadd (33417523/40000000) (8405916957/10000000000) (imul_nn (8380102297/10000000000) (838019541/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-25721547/10000000000) (25721547/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1984647949/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-963290427/5000000000) := imul_px (-1984647949/10000000000) (-963290427/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (185710191/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (607098601/2000000000) := imul_nn (185710191/625000000) (607098601/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (6326471107/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3232414327/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6364074257/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (50380843/19531250) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8 : (1200849/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1206063/524288) := imul_nn (1200849/524288) (1206063/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4701/2048) (2607/524288) (by norm_num) hx8
  have hc8 : (-3332847499/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6591149951/10000000000) := cos_encl2 _ (4701/2048) (isub (-3332847499/5000000000) (-6591149951/10000000000) (imul_py (-828557931/1250000000) (-6628381501/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_px (-744631/200000000) (744631/200000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1863625543/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1880128563/2500000000) := sin_encl2 _ (4701/2048) (iadd (1863625543/2500000000) (1880128563/2500000000) (imul_nn (935932741/1250000000) (116993039/156250000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-8239939/2500000000) (8239939/2500000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1122288423/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1091853717/5000000000) := imul_px (-1122288423/5000000000) (-1091853717/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2469743813/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1266212463/5000000000) := imul_nn (2469743813/10000000000) (1266212463/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1301045671/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5372974937/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27926040841/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14163708271/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9 : (2537455/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2548753/1048576) := imul_nn (2537455/1048576) (2548753/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4967/2048) (5649/1048576) (by norm_num) hx9
  have hc9 : (-1894444509/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1501384533/2000000000) := cos_encl2 _ (4967/2048) (isub (-1894444509/2500000000) (-1501384533/2000000000) (imul_py (-7542405077/10000000000) (-942786953/1250000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-35372959/10000000000) (35372959/10000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (652525393/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3303307853/5000000000) := sin_encl2 _ (4967/2048) (iadd (652525393/1000000000) (3303307853/5000000000) (imul_nn (820735897/1250000000) (328299123/500000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-20316623/5000000000) (20316623/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1199570487/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1168127813/5000000000) := imul_px (-1199570487/5000000000) (-1168127813/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (203074707/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (261458609/1250000000) := imul_nn (203074707/1000000000) (261458609/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4004612197/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1051211781/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29956787911/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15209542707/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp122 rp123 h1 h2
  have hx10 : (2659651/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2671293/1048576) := imul_nn (2659651/1048576) (2671293/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2603/1024) (5821/1048576) (by norm_num) hx10
  have hc10 : (-1657387667/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8224157313/10000000000) := cos_encl2 _ (2603/1024) (isub (-1657387667/2000000000) (-8224157313/10000000000) (imul_py (-8255611429/10000000000) (-8255484219/10000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-15663453/5000000000) (15663453/5000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5597210141/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (17777989/31250000) := sin_encl2 _ (2603/1024) (iadd (5597210141/10000000000) (17777989/31250000) (imul_nn (5643039833/10000000000) (1410781697/2500000000) pt72.2 hd10.1 (by norm_num)) (imul_nx (-11457423/2500000000) (11457423/2500000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1241443151/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1210071839/5000000000) := imul_px (-1241443151/5000000000) (-1210071839/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (205888157/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1704493451/10000000000) := imul_nn (205888157/1250000000) (1704493451/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1381584523/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (598955057/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31603893167/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6424715773/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11 : (346197/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (347691/131072) := imul_nn (346197/131072) (347691/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5421/2048) (747/131072) (by norm_num) hx11
  have hc11 : (-441427267/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8774294913/10000000000) := cos_encl2 _ (5421/2048) (isub (-441427267/500000000) (-8774294913/10000000000) (imul_py (-2200372899/2500000000) (-8801348657/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-1690859/625000000) (1690859/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1174183521/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (959426671/2000000000) := sin_encl2 _ (5421/2048) (iadd (1174183521/2500000000) (959426671/2000000000) (imul_nn (4746895173/10000000000) (2373486133/5000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-50161089/10000000000) (50161089/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-251643297/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2454551381/10000000000) := imul_px (-251643297/1000000000) (-2454551381/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (328470129/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (341836171/2500000000) := imul_nn (328470129/2500000000) (341836171/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1504952561/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3534999189/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32917773683/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33490923549/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12 : (1435123/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1441293/524288) := imul_nn (1435123/524288) (1441293/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2809/1024) (3085/524288) (by norm_num) hx12
  have hc12 : (-9239546767/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2298432379/2500000000) := cos_encl2 _ (2809/1024) (isub (-9239546767/10000000000) (-2298432379/2500000000) (imul_py (-9216717921/10000000000) (-4608279181/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-11414423/5000000000) (11414423/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3825405081/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3933937727/10000000000) := sin_encl2 _ (2809/1024) (iadd (3825405081/10000000000) (3933937727/10000000000) (imul_nn (3879637821/10000000000) (3879704987/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-2711637/500000000) (2711637/500000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2516326251/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-306963289/1250000000) := imul_px (-2516326251/10000000000) (-306963289/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (127723893/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (535690279/5000000000) := imul_nn (127723893/1250000000) (535690279/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (493578871/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1079292877/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33939564827/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34562304107/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp128 rp129 h1 h2
  have hx13 : (2962701/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2975475/1048576) := imul_nn (2962701/1048576) (2975475/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5799/2048) (6387/1048576) (by norm_num) hx13
  have hc13 : (-2385442121/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9504423091/10000000000) := cos_encl2 _ (5799/2048) (isub (-2385442121/2500000000) (-9504423091/10000000000) (imul_py (-238079603/250000000) (-1904601491/2000000000) pt81.1 hd13.1 (by norm_num)) (imul_px (-4646091/2500000000) (4646091/2500000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2992996089/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (777266591/2500000000) := sin_encl2 _ (5799/2048) (iadd (2992996089/10000000000) (777266591/2500000000) (imul_nn (1525501463/5000000000) (3051059527/10000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-58006837/10000000000) (58006837/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1246004017/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-608251453/2500000000) := imul_px (-1246004017/5000000000) (-608251453/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (766167163/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (405994883/5000000000) := imul_nn (766167163/10000000000) (405994883/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1998429163/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-270742587/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3470573199/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35374293873/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp131 rp132 h1 h2
  have hx14 : (3047911/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3061273/1048576) := imul_nn (3047911/1048576) (3061273/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2983/1024) (6681/1048576) (by norm_num) hx14
  have hc14 : (-4877245187/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9725426811/10000000000) := cos_encl2 _ (2983/1024) (isub (-4877245187/5000000000) (-9725426811/10000000000) (imul_py (-1948011489/2000000000) (-486992987/500000000) pt130.1 hd14.1 (by norm_num)) (imul_px (-14432929/10000000000) (14432929/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2203128357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1163645927/5000000000) := sin_encl2 _ (2983/1024) (iadd (2203128357/10000000000) (1163645927/5000000000) (imul_nn (453037423/2000000000) (283154137/1250000000) pt130.2 hd14.1 (by norm_num)) (imul_nx (-31029379/5000000000) (31029379/5000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-612658501/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2393469357/10000000000) := imul_px (-612658501/2500000000) (-2393469357/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (271099681/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (584688727/10000000000) := imul_nn (271099681/5000000000) (584688727/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4449063167/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-936795573/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4405991419/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (179794913/50000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1756491699/10000000000) (1060128333/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (38827799379/10000000000) (19889812251/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-4288609507/1250000000) (-16754285499/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3137707511/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (839131017/1000000000) := iadd (3137707511/5000000000) (839131017/1000000000) (iadd (20292145539/5000000000) (2618742573/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4921776129/10000000000) (-4127755493/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8568351323/5000000000) (-16522467821/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (1897697767/2500000000) (4092821089/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1707524757/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1083631217/2000000000) := isub (1707524757/5000000000) (1083631217/2000000000) (isub (2900172923/2500000000) (13008947153/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3137707511/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1707524757/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (67/128) (17/32) (177/160) (4214963/16777216) (3137707511/5000000000) (1707524757/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (351/320) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (141/128) with g2 | g2
    · 
      exact bx0 σ t h1 g1 h3 g2
    · 
      rcases le_total σ (133/256) with g3 | g3
      · 
        exact bx1 σ t h1 g3 g2 h4
      · 
        exact bx2 σ t g3 g1 g2 h4
  · 
    rcases le_total t (141/128) with g4 | g4
    · 
      exact bx3 σ t g1 h2 h3 g4
    · 
      exact bx4 σ t g1 h2 g4 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (351/320) ≤ |s.im| → |s.im| ≤ (177/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c49
end EM

#print axioms EM.RB_T120_c49.zeta_ne_zero_rect
