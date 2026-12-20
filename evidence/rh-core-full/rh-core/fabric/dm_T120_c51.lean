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

namespace RB_T120_c51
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

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb27 : (411979608250423/125000000000000) ≤ Real.log (((27:ℕ)):ℝ) ∧ Real.log (((27:ℕ)):ℝ) ≤ (3295836866005229/1000000000000000) :=
  log_next 26 (by norm_num) 40 (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) (411979608250423/125000000000000) (3295836866005229/1000000000000000) logb26.1 logb26.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb28 : (1666102255087129/500000000000000) ≤ Real.log (((28:ℕ)):ℝ) ∧ Real.log (((28:ℕ)):ℝ) ≤ (416525563772013/125000000000000) :=
  log_next 27 (by norm_num) 40 (411979608250423/125000000000000) (3295836866005229/1000000000000000) (1666102255087129/500000000000000) (416525563772013/125000000000000) logb27.1 logb27.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb29 : (420911978748191/125000000000000) ≤ Real.log (((29:ℕ)):ℝ) ∧ Real.log (((29:ℕ)):ℝ) ≤ (26938366639899/8000000000000) :=
  log_next 28 (by norm_num) 40 (1666102255087129/500000000000000) (416525563772013/125000000000000) (420911978748191/125000000000000) (26938366639899/8000000000000) logb28.1 logb28.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb30 : (3401197381661209/1000000000000000) ≤ Real.log (((30:ℕ)):ℝ) ∧ Real.log (((30:ℕ)):ℝ) ≤ (3401197381663057/1000000000000000) :=
  log_next 29 (by norm_num) 40 (420911978748191/125000000000000) (26938366639899/8000000000000) (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) logb29.1 logb29.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb31 : (3433987204484199/1000000000000000) ≤ Real.log (((31:ℕ)):ℝ) ∧ Real.log (((31:ℕ)):ℝ) ≤ (107312100140189/31250000000000) :=
  log_next 30 (by norm_num) 40 (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) (3433987204484199/1000000000000000) (107312100140189/31250000000000) logb30.1 logb30.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb32 : (3465735902798779/1000000000000000) ≤ Real.log (((32:ℕ)):ℝ) ∧ Real.log (((32:ℕ)):ℝ) ≤ (3465735902800629/1000000000000000) :=
  log_next 31 (by norm_num) 40 (3433987204484199/1000000000000000) (107312100140189/31250000000000) (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) logb31.1 logb31.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb33 : (874126890366383/250000000000000) ≤ Real.log (((33:ℕ)):ℝ) ∧ Real.log (((33:ℕ)):ℝ) ≤ (3496507561467383/1000000000000000) :=
  log_next 32 (by norm_num) 40 (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) (874126890366383/250000000000000) (3496507561467383/1000000000000000) logb32.1 logb32.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb34 : (3526360524615213/1000000000000000) ≤ Real.log (((34:ℕ)):ℝ) ∧ Real.log (((34:ℕ)):ℝ) ≤ (705272104923413/200000000000000) :=
  log_next 33 (by norm_num) 40 (874126890366383/250000000000000) (3496507561467383/1000000000000000) (3526360524615213/1000000000000000) (705272104923413/200000000000000) logb33.1 logb33.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb35 : (711069612297693/200000000000000) ≤ Real.log (((35:ℕ)):ℝ) ∧ Real.log (((35:ℕ)):ℝ) ≤ (1777674030745159/500000000000000) :=
  log_next 34 (by norm_num) 40 (3526360524615213/1000000000000000) (705272104923413/200000000000000) (711069612297693/200000000000000) (1777674030745159/500000000000000) logb34.1 logb34.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb36 : (3583518938455161/1000000000000000) ≤ Real.log (((36:ℕ)):ℝ) ∧ Real.log (((36:ℕ)):ℝ) ≤ (716703787691403/200000000000000) :=
  log_next 35 (by norm_num) 40 (711069612297693/200000000000000) (1777674030745159/500000000000000) (3583518938455161/1000000000000000) (716703787691403/200000000000000) logb35.1 logb35.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb37 : (144436716505731/40000000000000) ≤ Real.log (((37:ℕ)):ℝ) ∧ Real.log (((37:ℕ)):ℝ) ≤ (361091791264513/100000000000000) :=
  log_next 36 (by norm_num) 40 (3583518938455161/1000000000000000) (716703787691403/200000000000000) (144436716505731/40000000000000) (361091791264513/100000000000000) logb36.1 logb36.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb38 : (909396539931359/250000000000000) ≤ Real.log (((38:ℕ)):ℝ) ∧ Real.log (((38:ℕ)):ℝ) ≤ (909396539931823/250000000000000) :=
  log_next 37 (by norm_num) 40 (144436716505731/40000000000000) (361091791264513/100000000000000) (909396539931359/250000000000000) (909396539931823/250000000000000) logb37.1 logb37.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb39 : (457945205766087/125000000000000) ≤ Real.log (((39:ℕ)):ℝ) ∧ Real.log (((39:ℕ)):ℝ) ≤ (3663561646130553/1000000000000000) :=
  log_next 38 (by norm_num) 40 (909396539931359/250000000000000) (909396539931823/250000000000000) (457945205766087/125000000000000) (3663561646130553/1000000000000000) logb38.1 logb38.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb40 : (737775890822597/200000000000000) ≤ Real.log (((40:ℕ)):ℝ) ∧ Real.log (((40:ℕ)):ℝ) ≤ (3688879454114843/1000000000000000) :=
  log_next 39 (by norm_num) 40 (457945205766087/125000000000000) (3663561646130553/1000000000000000) (737775890822597/200000000000000) (3688879454114843/1000000000000000) logb39.1 logb39.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb41 : (928393016675839/250000000000000) ≤ Real.log (((41:ℕ)):ℝ) ∧ Real.log (((41:ℕ)):ℝ) ≤ (742714413341043/200000000000000) :=
  log_next 40 (by norm_num) 40 (737775890822597/200000000000000) (3688879454114843/1000000000000000) (928393016675839/250000000000000) (742714413341043/200000000000000) logb40.1 logb40.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb42 : (233604351142651/62500000000000) ≤ Real.log (((42:ℕ)):ℝ) ∧ Real.log (((42:ℕ)):ℝ) ≤ (934417404571069/250000000000000) :=
  log_next 41 (by norm_num) 40 (928393016675839/250000000000000) (742714413341043/200000000000000) (233604351142651/62500000000000) (934417404571069/250000000000000) logb41.1 logb41.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb43 : (376120011569261/100000000000000) ≤ Real.log (((43:ℕ)):ℝ) ∧ Real.log (((43:ℕ)):ℝ) ≤ (3761200115694471/1000000000000000) :=
  log_next 42 (by norm_num) 40 (233604351142651/62500000000000) (934417404571069/250000000000000) (376120011569261/100000000000000) (3761200115694471/1000000000000000) logb42.1 logb42.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb44 : (946047408479327/250000000000000) ≤ Real.log (((44:ℕ)):ℝ) ∧ Real.log (((44:ℕ)):ℝ) ≤ (378418963391917/100000000000000) :=
  log_next 43 (by norm_num) 40 (376120011569261/100000000000000) (3761200115694471/1000000000000000) (946047408479327/250000000000000) (378418963391917/100000000000000) logb43.1 logb43.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((168048141/500000000) ≤ Real.cos (2515/2048) ∧ Real.cos (2515/2048) ≤ (3360962821/10000000000)) ∧ ((2354569081/2500000000) ≤ Real.sin (2515/2048) ∧ Real.sin (2515/2048) ≤ (376731053/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((13118811/625000000) ≤ Real.cos (1587/1024) ∧ Real.cos (1587/1024) ≤ (209900977/10000000000)) ∧ ((2499449209/2500000000) ≤ Real.sin (1587/1024) ∧ Real.sin (1587/1024) ≤ (9997796837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-283170407/1250000000) ≤ Real.cos (3685/2048) ∧ Real.cos (3685/2048) ≤ (-453072651/2000000000)) ∧ ((2435006793/2500000000) ≤ Real.sin (3685/2048) ∧ Real.sin (3685/2048) ≤ (9740027173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2094045021/5000000000) ≤ Real.cos (2051/1024) ∧ Real.cos (2051/1024) ≤ (-4188090041/10000000000)) ∧ ((9080743461/10000000000) ≤ Real.sin (2051/1024) ∧ Real.sin (2051/1024) ≤ (4540371731/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6844949593/10000000000) ≤ Real.cos (4761/2048) ∧ Real.cos (4761/2048) ≤ (-855618699/1250000000)) ∧ ((911271991/1250000000) ≤ Real.sin (4761/2048) ∧ Real.sin (4761/2048) ≤ (7290175929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7743876119/10000000000) ≤ Real.cos (5031/2048) ∧ Real.cos (5031/2048) ≤ (-3871938059/5000000000)) ∧ ((1581778719/2500000000) ≤ Real.sin (5031/2048) ∧ Real.sin (5031/2048) ≤ (6327114877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8956398651/10000000000) ≤ Real.cos (2745/1024) ∧ Real.cos (2745/1024) ≤ (-179127973/200000000)) ∧ ((2223899909/5000000000) ≤ Real.sin (2745/1024) ∧ Real.sin (2745/1024) ≤ (4447799819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9627187531/10000000000) ≤ Real.cos (5873/2048) ∧ Real.cos (5873/2048) ≤ (-962718753/1000000000)) ∧ ((541008697/2000000000) ≤ Real.sin (5873/2048) ∧ Real.sin (5873/2048) ≤ (1352521743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4908696881/5000000000) ≤ Real.cos (3021/1024) ∧ Real.cos (3021/1024) ≤ (-9817393761/10000000000)) ∧ ((38046181/200000000) ≤ Real.sin (3021/1024) ∧ Real.sin (3021/1024) ≤ (1902309051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-99348069/100000000) ≤ Real.cos (775/256) ∧ Real.cos (775/256) ≤ (-9934806899/10000000000)) ∧ ((142500651/1250000000) ≤ Real.sin (775/256) ∧ Real.sin (775/256) ≤ (1140005209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2497797079/2500000000) ≤ Real.cos (1587/512) ∧ Real.cos (1587/512) ≤ (-1998237663/2000000000)) ∧ ((52463683/1250000000) ≤ Real.sin (1587/512) ∧ Real.sin (1587/512) ≤ (83941893/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9996649293/10000000000) ≤ Real.cos (6487/2048) ∧ Real.cos (6487/2048) ≤ (-2499162323/2500000000)) ∧ ((-258849237/10000000000) ≤ Real.sin (6487/2048) ∧ Real.sin (6487/2048) ≤ (-64712309/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9959659651/10000000000) ≤ Real.cos (3309/1024) ∧ Real.cos (3309/1024) ≤ (-199193193/200000000)) ∧ ((-179463607/2000000000) ≤ Real.sin (3309/1024) ∧ Real.sin (3309/1024) ≤ (-448659017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1977422587/2000000000) ≤ Real.cos (3371/1024) ∧ Real.cos (3371/1024) ≤ (-4943556467/5000000000)) ∧ ((-749165841/5000000000) ≤ Real.sin (3371/1024) ∧ Real.sin (3371/1024) ≤ (-1498331681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-4755569133/5000000000) ≤ Real.cos (7077/2048) ∧ Real.cos (7077/2048) ≤ (-1902227653/2000000000)) ∧ ((-77210139/250000000) ≤ Real.sin (7077/2048) ∧ Real.sin (7077/2048) ≤ (-3088405559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9345590991/10000000000) ≤ Real.cos (7179/2048) ∧ Real.cos (7179/2048) ≤ (-934559099/1000000000)) ∧ ((-889519851/2500000000) ≤ Real.sin (7179/2048) ∧ Real.sin (7179/2048) ≤ (-3558079403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2291662811/2500000000) ≤ Real.cos (1819/512) ∧ Real.cos (1819/512) ≤ (-9166651243/10000000000)) ∧ ((-799312329/2000000000) ≤ Real.sin (1819/512) ∧ Real.sin (1819/512) ≤ (-999140411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-1794725173/2000000000) ≤ Real.cos (3685/1024) ∧ Real.cos (3685/1024) ≤ (-1121703233/1250000000)) ∧ ((-1103234983/2500000000) ≤ Real.sin (3685/1024) ∧ Real.sin (3685/1024) ≤ (-4412939931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-2140434899/2500000000) ≤ Real.cos (3773/1024) ∧ Real.cos (3773/1024) ≤ (-1712347919/2000000000)) ∧ ((-206675069/400000000) ≤ Real.sin (3773/1024) ∧ Real.sin (3773/1024) ≤ (-1291719181/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4172683453/5000000000) ≤ Real.cos (7629/2048) ∧ Real.cos (7629/2048) ≤ (-1669073381/2000000000)) ∧ ((-1377380921/2500000000) ≤ Real.sin (7629/2048) ∧ Real.sin (7629/2048) ≤ (-5509523683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-7895914277/10000000000) ≤ Real.cos (7787/2048) ∧ Real.cos (7787/2048) ≤ (-1973978569/2500000000)) ∧ ((-6136329337/10000000000) ≤ Real.sin (7787/2048) ∧ Real.sin (7787/2048) ≤ (-767041167/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-7665951379/10000000000) ≤ Real.cos (3931/1024) ∧ Real.cos (3931/1024) ≤ (-3832975689/5000000000)) ∧ ((-6421307457/10000000000) ≤ Real.sin (3931/1024) ∧ Real.sin (3931/1024) ≤ (-100332929/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1486449189/2000000000) ≤ Real.cos (7935/2048) ∧ Real.cos (7935/2048) ≤ (-929030743/1250000000)) ∧ ((-3345210017/5000000000) ≤ Real.sin (7935/2048) ∧ Real.sin (7935/2048) ≤ (-6690420033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-899485411/1250000000) ≤ Real.cos (4003/1024) ∧ Real.cos (4003/1024) ≤ (-7195883287/10000000000)) ∧ ((-6944009197/10000000000) ≤ Real.sin (4003/1024) ∧ Real.sin (4003/1024) ≤ (-1736002299/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-6961396667/10000000000) ≤ Real.cos (4037/1024) ∧ Real.cos (4037/1024) ≤ (-3480698333/5000000000)) ∧ ((-89738297/125000000) ≤ Real.sin (4037/1024) ∧ Real.sin (4037/1024) ≤ (-7179063759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-840808199/1250000000) ≤ Real.cos (2035/512) ∧ Real.cos (2035/512) ≤ (-6726465591/10000000000)) ∧ ((-924954903/1250000000) ≤ Real.sin (2035/512) ∧ Real.sin (2035/512) ≤ (-7399639223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-3244132813/5000000000) ≤ Real.cos (8205/2048) ∧ Real.cos (8205/2048) ≤ (-415249/640000)) ∧ ((-7609363257/10000000000) ≤ Real.sin (8205/2048) ∧ Real.sin (8205/2048) ≤ (-951170407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-3125577911/5000000000) ≤ Real.cos (2067/512) ∧ Real.cos (2067/512) ≤ (-6251155821/10000000000)) ∧ ((-195133049/250000000) ≤ Real.sin (2067/512) ∧ Real.sin (2067/512) ≤ (-7805321959/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-751991849/1250000000) ≤ Real.cos (8329/2048) ∧ Real.cos (8329/2048) ≤ (-6015934791/10000000000)) ∧ ((-7988024073/10000000000) ≤ Real.sin (8329/2048) ∧ Real.sin (8329/2048) ≤ (-998503009/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-5783346637/10000000000) ≤ Real.cos (2097/512) ∧ Real.cos (2097/512) ≤ (-1445836659/2500000000)) ∧ ((-8157996181/10000000000) ≤ Real.sin (2097/512) ∧ Real.sin (2097/512) ≤ (-407899809/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-1329095357/2500000000) ≤ Real.cos (8503/2048) ∧ Real.cos (8503/2048) ≤ (-5316381427/10000000000)) ∧ ((-1693943193/2000000000) ≤ Real.sin (8503/2048) ∧ Real.sin (8503/2048) ≤ (-2117428991/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((1655164069/5000000000) ≤ Real.cos (1263/1024) ∧ Real.cos (1263/1024) ≤ (3310328139/10000000000)) ∧ ((9436192431/10000000000) ≤ Real.sin (1263/1024) ∧ Real.sin (1263/1024) ≤ (589762027/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((36608649/2500000000) ≤ Real.cos (3187/2048) ∧ Real.cos (3187/2048) ≤ (146434597/10000000000)) ∧ ((9998927787/10000000000) ≤ Real.sin (3187/2048) ∧ Real.sin (3187/2048) ≤ (2499731947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-1168319973/5000000000) ≤ Real.cos (925/512) ∧ Real.cos (925/512) ≤ (-467327989/2000000000)) ∧ ((4861587029/5000000000) ≤ Real.sin (925/512) ∧ Real.sin (925/512) ≤ (9723174059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-4267738477/10000000000) ≤ Real.cos (515/256) ∧ Real.cos (515/256) ≤ (-1066934619/2500000000)) ∧ ((9043583819/10000000000) ≤ Real.sin (515/256) ∧ Real.sin (515/256) ≤ (452179191/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-1728953799/2500000000) ≤ Real.cos (4781/2048) ∧ Real.cos (4781/2048) ≤ (-1383163039/2000000000)) ∧ ((45143651/62500000) ≤ Real.sin (4781/2048) ∧ Real.sin (4781/2048) ≤ (7222984161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-7808345523/10000000000) ≤ Real.cos (1263/512) ∧ Real.cos (1263/512) ≤ (-3904172761/5000000000)) ∧ ((3123689333/5000000000) ≤ Real.sin (1263/512) ∧ Real.sin (1263/512) ≤ (6247378667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-9005783677/10000000000) ≤ Real.cos (5513/2048) ∧ Real.cos (5513/2048) ≤ (-2251445919/2500000000)) ∧ ((2173468447/5000000000) ≤ Real.sin (5513/2048) ∧ Real.sin (5513/2048) ≤ (869387379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-293334563/312500000) ≤ Real.cos (5713/2048) ∧ Real.cos (5713/2048) ≤ (-1877341203/2000000000)) ∧ ((431018963/1250000000) ≤ Real.sin (5713/2048) ∧ Real.sin (5713/2048) ≤ (689630341/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-1931645099/2000000000) ≤ Real.cos (5897/2048) ∧ Real.cos (5897/2048) ≤ (-4829112747/5000000000)) ∧ ((103681669/400000000) ≤ Real.sin (5897/2048) ∧ Real.sin (5897/2048) ≤ (1296020863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-9840752393/10000000000) ≤ Real.cos (1517/512) ∧ Real.cos (1517/512) ≤ (-1230094049/1250000000)) ∧ ((1777524219/10000000000) ≤ Real.sin (1517/512) ∧ Real.sin (1517/512) ≤ (88876211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-9948478643/10000000000) ≤ Real.cos (3113/1024) ∧ Real.cos (3113/1024) ≤ (-4974239321/5000000000)) ∧ ((1013791251/10000000000) ≤ Real.sin (3113/1024) ∧ Real.sin (3113/1024) ≤ (253447813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-4997926589/5000000000) ≤ Real.cos (6375/2048) ∧ Real.cos (6375/2048) ≤ (-9995853177/10000000000)) ∧ ((143978519/5000000000) ≤ Real.sin (6375/2048) ∧ Real.sin (6375/2048) ≤ (287957039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-312261503/312500000) ≤ Real.cos (3257/1024) ∧ Real.cos (3257/1024) ≤ (-1998473619/2000000000)) ∧ ((-12206709/312500000) ≤ Real.sin (3257/1024) ∧ Real.sin (3257/1024) ≤ (-390614687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-9946461197/10000000000) ≤ Real.cos (3323/1024) ∧ Real.cos (3323/1024) ≤ (-2486615299/2500000000)) ∧ ((-1033397153/10000000000) ≤ Real.sin (3323/1024) ∧ Real.sin (3323/1024) ≤ (-32293661/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-9865704533/10000000000) ≤ Real.cos (3385/1024) ∧ Real.cos (3385/1024) ≤ (-2466426133/2500000000)) ∧ ((-1633362811/10000000000) ≤ Real.sin (3385/1024) ∧ Real.sin (3385/1024) ≤ (-163336281/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-1951055113/2000000000) ≤ Real.cos (861/256) ∧ Real.cos (861/256) ≤ (-2438818891/2500000000)) ∧ ((-1099386041/5000000000) ≤ Real.sin (861/256) ∧ Real.sin (861/256) ≤ (-2198772081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-4810253059/5000000000) ≤ Real.cos (875/256) ∧ Real.cos (875/256) ≤ (-9620506117/10000000000)) ∧ ((-2728710693/10000000000) ≤ Real.sin (875/256) ∧ Real.sin (875/256) ≤ (-682177673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-9464879151/10000000000) ≤ Real.cos (7107/2048) ∧ Real.cos (7107/2048) ≤ (-189297583/200000000)) ∧ ((-806848137/2500000000) ≤ Real.sin (7107/2048) ∧ Real.sin (7107/2048) ≤ (-3227392547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-1161558737/1250000000) ≤ Real.cos (7209/2048) ∧ Real.cos (7209/2048) ≤ (-1858493979/2000000000)) ∧ ((-92364777/250000000) ≤ Real.sin (7209/2048) ∧ Real.sin (7209/2048) ≤ (-3694591079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-2276277153/2500000000) ≤ Real.cos (7307/2048) ∧ Real.cos (7307/2048) ≤ (-9105108611/10000000000)) ∧ ((-413485153/1000000000) ≤ Real.sin (7307/2048) ∧ Real.sin (7307/2048) ≤ (-4134851529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-8697394567/10000000000) ≤ Real.cos (7491/2048) ∧ Real.cos (7491/2048) ≤ (-4348697283/5000000000)) ∧ ((-4935111727/10000000000) ≤ Real.sin (7491/2048) ∧ Real.sin (7491/2048) ≤ (-2467555863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-211999133/250000000) ≤ Real.cos (3789/1024) ∧ Real.cos (3789/1024) ≤ (-8479965319/10000000000)) ∧ ((-2650008877/5000000000) ≤ Real.sin (3789/1024) ∧ Real.sin (3789/1024) ≤ (-5300017753/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-41291327/50000000) ≤ Real.cos (7661/2048) ∧ Real.cos (7661/2048) ≤ (-8258265399/10000000000)) ∧ ((-5639242201/10000000000) ≤ Real.sin (7661/2048) ∧ Real.sin (7661/2048) ≤ (-28196211/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((-250900903/312500000) ≤ Real.cos (3871/1024) ∧ Real.cos (3871/1024) ≤ (-1605765779/2000000000)) ∧ ((-1490341961/2500000000) ≤ Real.sin (3871/1024) ∧ Real.sin (3871/1024) ≤ (-5961367843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((-7796017139/10000000000) ≤ Real.cos (1955/512) ∧ Real.cos (1955/512) ≤ (-3898008569/5000000000)) ∧ ((-250510253/400000000) ≤ Real.sin (1955/512) ∧ Real.sin (1955/512) ≤ (-1565689081/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-189037309/250000000) ≤ Real.cos (7895/2048) ∧ Real.cos (7895/2048) ≤ (-7561492359/10000000000)) ∧ ((-3271996077/5000000000) ≤ Real.sin (7895/2048) ∧ Real.sin (7895/2048) ≤ (-6543992153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-1464696233/2000000000) ≤ Real.cos (249/64) ∧ Real.cos (249/64) ≤ (-1830870291/2500000000)) ∧ ((-6809304197/10000000000) ≤ Real.sin (249/64) ∧ Real.sin (249/64) ≤ (-1702326049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-1416612643/2000000000) ≤ Real.cos (8039/2048) ∧ Real.cos (8039/2048) ≤ (-3541531607/5000000000)) ∧ ((-3529526013/5000000000) ≤ Real.sin (8039/2048) ∧ Real.sin (8039/2048) ≤ (-282362081/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((-6602698737/10000000000) ≤ Real.cos (4087/1024) ∧ Real.cos (4087/1024) ≤ (-412668671/625000000)) ∧ ((-7510284243/10000000000) ≤ Real.sin (4087/1024) ∧ Real.sin (4087/1024) ≤ (-3755142121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-795131251/1250000000) ≤ Real.cos (8239/2048) ∧ Real.cos (8239/2048) ≤ (-6361050007/10000000000)) ∧ ((-1543205013/2000000000) ≤ Real.sin (8239/2048) ∧ Real.sin (8239/2048) ≤ (-964503133/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-293927443/500000000) ≤ Real.cos (2091/512) ∧ Real.cos (2091/512) ≤ (-5878548859/10000000000)) ∧ ((-404483199/500000000) ≤ Real.sin (2091/512) ∧ Real.sin (2091/512) ≤ (-8089663979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-5407056217/10000000000) ≤ Real.cos (8481/2048) ∧ Real.cos (8481/2048) ≤ (-675882027/1250000000)) ∧ ((-4206059411/5000000000) ≤ Real.sin (8481/2048) ∧ Real.sin (8481/2048) ≤ (-8412118821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-1292716503/2500000000) ≤ Real.cos (4269/1024) ∧ Real.cos (4269/1024) ≤ (-5170866011/10000000000)) ∧ ((-1069916357/1250000000) ≤ Real.sin (4269/1024) ∧ Real.sin (4269/1024) ≤ (-1711866171/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-986983603/2000000000) ≤ Real.cos (4297/1024) ∧ Real.cos (4297/1024) ≤ (-2467459007/5000000000)) ∧ ((-8697504481/10000000000) ≤ Real.sin (4297/1024) ∧ Real.sin (4297/1024) ≤ (-54359403/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-4703900507/10000000000) ≤ Real.cos (1081/256) ∧ Real.cos (1081/256) ≤ (-2351950253/5000000000)) ∧ ((-8824586111/10000000000) ≤ Real.sin (1081/256) ∧ Real.sin (1081/256) ≤ (-882458611/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-894796061/2000000000) ≤ Real.cos (8701/2048) ∧ Real.cos (8701/2048) ≤ (-279623769/625000000)) ∧ ((-4471674749/5000000000) ≤ Real.sin (8701/2048) ∧ Real.sin (8701/2048) ≤ (-8943349497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨41, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5030445583/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2530157137/5000000000) := imul_nn (5030445583/10000000000) (2530157137/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4925601677/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2477765021/5000000000) := imul_nn (4925601677/10000000000) (2477765021/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15030445583/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7530157137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4925601677/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2477765021/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1917181743/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1955471269/10000000000) := imul_nn (1917181743/10000000000) (1955471269/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1352250119/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2721502591/5000000000) := imul_nn (1352250119/2500000000) (2721502591/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8473813663/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17015785543/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10334602153/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1299816903/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (8808157/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (15167571/1250000000) := imul_nn (8808157/1000000000) (15167571/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1242882729/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1249810929/2500000000) := imul_nn (1242882729/2500000000) (1249810929/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (532365903/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17137126111/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15306133069/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (769888947/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-257400417/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-495173899/5000000000) := imul_px (-257400417/2500000000) (-495173899/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (432472749/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2179855943/5000000000) := imul_nn (432472749/1000000000) (2179855943/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4001526807/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16146778313/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19630860559/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9878745413/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1726097313/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1681636071/10000000000) := imul_px (-1726097313/10000000000) (-1681636071/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3673831971/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1857362157/5000000000) := imul_nn (3673831971/10000000000) (1857362157/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2856001983/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7232571121/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2330469253/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1173610757/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2162879413/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-33082007/156250000) := imul_px (-2162879413/10000000000) (-33082007/156250000) hp7 hc7 (by norm_num)
  have hi7 : (3076168073/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1560010037/5000000000) := imul_nn (3076168073/10000000000) (1560010037/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6058565251/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6173946897/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26380860603/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13296117607/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-486546471/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1193936759/5000000000) := imul_px (-486546471/2000000000) (-1193936759/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2544777311/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (517873907/2000000000) := imul_nn (2544777311/10000000000) (517873907/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (9684398147/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2490005069/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14462818957/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29181604749/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2592397861/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1274092743/5000000000) := imul_px (-2592397861/10000000000) (-1274092743/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2077509141/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2122630417/10000000000) := imul_nn (2077509141/10000000000) (2122630417/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3546000143/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (741183479/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6200629411/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15652117583/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2675971437/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-658446789/2500000000) := imul_px (-2675971437/10000000000) (-658446789/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (166996057/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1713864599/10000000000) := imul_nn (166996057/1000000000) (1713864599/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4416028849/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2389023817/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (261384861/80000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6603619953/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2708139467/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-533524669/2000000000) := imul_px (-2708139467/10000000000) (-533524669/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (131321103/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1356532813/10000000000) := imul_nn (131321103/1000000000) (1356532813/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (853944691/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2110424289/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6797263731/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17187316289/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1352031911/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-133280157/500000000) := imul_px (-1352031911/5000000000) (-133280157/500000000) hp12 hc12 (by norm_num)
  have hi12 : (200200281/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (521689109/5000000000) := imul_nn (200200281/2000000000) (521689109/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-24904361/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-555178851/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1749366003/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8854502699/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-534944121/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2638858999/10000000000) := imul_px (-534944121/2000000000) (-2638858999/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (90809937/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (766679/10000000) := imul_nn (90809937/1250000000) (766679/10000000) hp13 hs13 (by norm_num)
  have hS13 : (-734179009/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-63880757/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8928449889/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9046172449/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-656762769/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1296818867/5000000000) := imul_px (-656762769/2500000000) (-1296818867/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (121658803/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (525138863/10000000000) := imul_nn (121658803/2500000000) (525138863/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6297946121/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-90432431/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2262527173/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36709828659/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-641769129/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-634052511/2500000000) := imul_px (-641769129/2500000000) (-634052511/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (68674337/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (77767831/2500000000) := imul_nn (68674337/2500000000) (77767831/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-8865022637/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2080971407/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9118783029/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37020899983/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3243301/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3257051/1048576) := imul_nn (3243301/1048576) (3257051/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1587/512) (6875/1048576) (by norm_num) hx16
  have hc16 : (-4996970073/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1997644347/2000000000) := cos_encl2 _ (1587/512) (isub (-4996970073/5000000000) (-1997644347/2000000000) (imul_py (-2497797079/2500000000) (-1998194713/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-275183/1000000000) (275183/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (177096553/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (485216801/10000000000) := sin_encl2 _ (1587/512) (iadd (177096553/5000000000) (485216801/10000000000) (imul_nn (209850221/5000000000) (83941893/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8188417/1250000000) (8188417/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-624621557/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2470155987/10000000000) := imul_px (-624621557/2500000000) (-2470155987/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (87594393/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (121304259/10000000000) := imul_nn (87594393/10000000000) (121304259/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2272701773/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2158808323/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36562726509/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18571102121/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1657171/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1664173/524288) := imul_nn (1657171/524288) (1664173/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6487/2048) (3501/524288) (by norm_num) hx17
  have hc17 : (-156224653/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4997348957/5000000000) := cos_encl2 _ (6487/2048) (isub (-156224653/156250000) (-4997348957/5000000000) (imul_py (-9996649293/10000000000) (-9996426413/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-1728499/10000000000) (1728499/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-162801569/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-192089563/10000000000) := sin_encl2 _ (6487/2048) (iadd (-162801569/5000000000) (-192089563/10000000000) (imul_py (-258849237/10000000000) (-32355433/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-66753901/10000000000) (66753901/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-75780133/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-599347247/2500000000) := imul_px (-75780133/312500000) (-599347247/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-9871301/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-4607577/1000000000) := imul_px (-9871301/1250000000) (-4607577/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13788473121/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13191430603/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (36483756101/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4637016059/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3381207/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3395625/1048576) := imul_nn (3381207/1048576) (3395625/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3309/1024) (7209/1048576) (by norm_num) hx18
  have hc18 : (-9965828747/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1244156897/1250000000) := cos_encl2 _ (3309/1024) (isub (-9965828747/10000000000) (-1244156897/1250000000) (imul_py (-9959659651/10000000000) (-622464017/625000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-771137/1250000000) (771137/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-241447769/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-414411893/5000000000) := sin_encl2 _ (3309/1024) (iadd (-241447769/2500000000) (-414411893/5000000000) (imul_py (-179463607/2000000000) (-897296827/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68473041/10000000000) (68473041/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2348969709/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2319664739/10000000000) := imul_px (-2348969709/10000000000) (-2319664739/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-227639271/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-24145283/1250000000) := imul_px (-227639271/10000000000) (-24145283/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-1613744283/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-7755547671/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3625611683/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (576608847/156250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (430557/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (432419/131072) := imul_nn (430557/131072) (432419/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3371/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-1979551107/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9876220921/10000000000) := cos_encl2 _ (3371/1024) (isub (-1979551107/2000000000) (-9876220921/10000000000) (imul_py (-1977422587/2000000000) (-9886863521/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-53213/50000000) (53213/50000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1568559513/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-357016513/2500000000) := sin_encl2 _ (3371/1024) (iadd (-1568559513/10000000000) (-357016513/2500000000) (imul_py (-749165841/5000000000) (-1498293883/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-70227831/10000000000) (70227831/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2270702431/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-447969653/2000000000) := imul_px (-2270702431/10000000000) (-447969653/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-359852483/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-323874009/10000000000) := imul_px (-359852483/10000000000) (-323874009/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18408145261/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17750943607/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (35896264347/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (36579092199/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3504431/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3519185/1048576) := imul_nn (3504431/1048576) (3519185/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6859/2048) (7377/1048576) (by norm_num) hx20
  have hc20 : (-1224990883/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4885346867/5000000000) := cos_encl2 _ (6859/2048) (isub (-1224990883/1250000000) (-4885346867/5000000000) (imul_py (-4892715741/5000000000) (-2446297329/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-7247791/5000000000) (7247791/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2129263047/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-398305207/2000000000) := sin_encl2 _ (6859/2048) (iadd (-2129263047/10000000000) (-398305207/2000000000) (imul_py (-2060420037/10000000000) (-412073809/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6884301/1000000000) (6884301/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-68479117/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1079687359/5000000000) := imul_px (-68479117/312500000) (-1079687359/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-119029501/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-440137731/10000000000) := imul_px (-119029501/2500000000) (-440137731/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4119895401/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-796412733/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (35420146343/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (9034738617/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3561535/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3576769/1048576) := imul_nn (3561535/1048576) (3576769/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (6971/2048) (7617/1048576) (by norm_num) hx21
  have hc21 : (-4838504753/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9639094291/10000000000) := cos_encl2 _ (6971/2048) (isub (-4838504753/5000000000) (-9639094291/10000000000) (imul_py (-9658179309/10000000000) (-1207240561/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-18830197/10000000000) (18830197/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-532474431/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2521987079/10000000000) := sin_encl2 _ (6971/2048) (iadd (-532474431/2000000000) (-2521987079/10000000000) (imul_py (-1296106907/5000000000) (-129607271/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-70158341/10000000000) (70158341/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2111697937/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-415710853/2000000000) := imul_px (-2111697937/10000000000) (-415710853/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-580977603/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-543836053/10000000000) := imul_px (-580977603/10000000000) (-543836053/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11355587471/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2198887259/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1741958437/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7119023683/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3615699/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3631149/1048576) := imul_nn (3615699/1048576) (3631149/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7077/2048) (7725/1048576) (by norm_num) hx22
  have hc22 : (-2383472741/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-474406373/500000000) := cos_encl2 _ (7077/2048) (isub (-2383472741/2500000000) (-474406373/500000000) (imul_py (-4755569133/5000000000) (-4755440079/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-11376349/5000000000) (11376349/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3158475391/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-754562979/2500000000) := sin_encl2 _ (7077/2048) (iadd (-3158475391/10000000000) (-754562979/2500000000) (imul_py (-77210139/250000000) (-3088321747/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-70069831/10000000000) (70069831/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1016316911/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1998596259/10000000000) := imul_px (-1016316911/5000000000) (-1998596259/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-673389693/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-31788501/500000000) := imul_px (-673389693/10000000000) (-31788501/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-6185952191/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23987468849/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (34165779047/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6991869679/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (458491/131072) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (460421/131072) := imul_nn (458491/131072) (460421/131072) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7179/2048) (965/131072) (by norm_num) hx23
  have hc23 : (-9371786873/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9319141821/10000000000) := cos_encl2 _ (7179/2048) (isub (-9371786873/10000000000) (-9319141821/10000000000) (imul_py (-9345590991/10000000000) (-9345337703/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-13097941/5000000000) (13097941/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3626885063/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-109036791/312500000) := sin_encl2 _ (7179/2048) (iadd (-3626885063/10000000000) (-109036791/312500000) (imul_py (-889519851/2500000000) (-3557982971/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-68805659/10000000000) (68805659/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-977077061/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1919519087/10000000000) := imul_px (-977077061/5000000000) (-1919519087/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-47266149/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-71868661/1000000000) := imul_px (-47266149/625000000) (-71868661/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13348981443/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-809593373/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (33409520663/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (6848132357/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3717259/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3733365/1048576) := imul_nn (3717259/1048576) (3733365/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1819/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-1839468919/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-228392189/250000000) := cos_encl2 _ (1819/512) (isub (-1839468919/2000000000) (-228392189/250000000) (imul_py (-2291662811/2500000000) (-9166380911/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-30693351/10000000000) (30693351/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-406696097/1000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-3926044457/10000000000) := sin_encl2 _ (1819/512) (iadd (-406696097/1000000000) (-3926044457/10000000000) (imul_py (-799312329/2000000000) (-1998221891/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-2815973/400000000) (2815973/400000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1877401269/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-115112871/625000000) := imul_px (-1877401269/10000000000) (-115112871/625000000) hp24 hc24 (by norm_num)
  have hi24 : (-830165447/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-791512619/10000000000) := imul_px (-830165447/10000000000) (-791512619/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-5715072831/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1734299617/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2036209701/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (16724574583/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3765497/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3781383/1048576) := imul_nn (3765497/1048576) (3781383/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3685/1024) (7943/1048576) (by norm_num) hx25
  have hc25 : (-225176351/250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-893994023/1000000000) := cos_encl2 _ (3685/1024) (isub (-225176351/250000000) (-893994023/1000000000) (imul_py (-1794725173/2000000000) (-1794673681/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-1337127/400000000) (1337127/400000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4480915463/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-434483779/1000000000) := sin_encl2 _ (3685/1024) (iadd (-4480915463/10000000000) (-434483779/1000000000) (imul_py (-1103234983/2500000000) (-4412813321/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67975531/10000000000) (67975531/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-225176539/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-176564557/1000000000) := imul_px (-225176539/1250000000) (-176564557/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-896183841/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-858109047/10000000000) := imul_px (-896183841/10000000000) (-858109047/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30376776467/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14757219721/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (253465371/80000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (32591040119/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1905689/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1913831/524288) := imul_nn (1905689/524288) (1913831/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1865/512) (4071/524288) (by norm_num) hx26
  have hc26 : (-2202097601/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-8733538693/10000000000) := cos_encl2 _ (1865/512) (isub (-2202097601/2500000000) (-8733538693/10000000000) (imul_py (-8771096757/10000000000) (-438541617/500000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-37293647/10000000000) (37293647/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-4871007337/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1183662659/2500000000) := sin_encl2 _ (1865/512) (iadd (-4871007337/10000000000) (-1183662659/2500000000) (imul_py (-2401450691/5000000000) (-4802756591/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-13621191/2000000000) (13621191/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1727468659/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-845562969/5000000000) := imul_px (-1727468659/10000000000) (-845562969/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-119410473/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-229199491/2500000000) := imul_px (-119410473/1250000000) (-229199491/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-16052122563/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1560278269/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (30727887591/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6334848431/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (240961/65536) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (241983/65536) := imul_nn (240961/65536) (241983/65536) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3773/1024) (511/65536) (by norm_num) hx27
  have hc27 : (-8602026981/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4260595973/5000000000) := cos_encl2 _ (3773/1024) (isub (-8602026981/10000000000) (-4260595973/5000000000) (imul_py (-2140434899/2500000000) (-8561479331/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-8057477/2000000000) (8057477/2000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-2616817337/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5099961709/10000000000) := sin_encl2 _ (3773/1024) (iadd (-2616817337/5000000000) (-5099961709/10000000000) (imul_py (-206675069/400000000) (-2583359829/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-66757949/10000000000) (66757949/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1655462031/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-25295709/156250000) := imul_px (-1655462031/10000000000) (-25295709/156250000) hp27 hc27 (by norm_num)
  have hi27 : (-1007214173/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-48446611/500000000) := imul_px (-1007214173/10000000000) (-48446611/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-33759707157/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8206122689/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (14860336709/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (6141061987/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1948823/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1957225/524288) := imul_nn (1948823/524288) (1957225/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7629/2048) (4201/524288) (by norm_num) hx28
  have hc28 : (-8389513461/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2075238111/2500000000) := cos_encl2 _ (7629/2048) (isub (-8389513461/10000000000) (-2075238111/2500000000) (imul_py (-4172683453/5000000000) (-8345098999/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-8829311/2000000000) (8829311/2000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-5576393203/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1088495459/2000000000) := sin_encl2 _ (7629/2048) (iadd (-5576393203/10000000000) (-1088495459/2000000000) (imul_py (-1377380921/2500000000) (-2754673407/5000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-66869519/10000000000) (66869519/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1585470117/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1548444393/10000000000) := imul_px (-1585470117/10000000000) (-1548444393/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-105383999/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1015229699/10000000000) := imul_px (-105383999/1000000000) (-1015229699/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17672588637/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34372935149/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (7166708357/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (7422520059/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (3939121/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3955919/1048576) := imul_nn (3939121/1048576) (3955919/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (3855/1024) (8399/1048576) (by norm_num) hx29
  have hc29 : (-4083865403/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-8073991511/10000000000) := cos_encl2 _ (3855/1024) (isub (-4083865403/5000000000) (-8073991511/10000000000) (imul_py (-8120991417/10000000000) (-81207309/100000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-46739389/10000000000) (46739389/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-2950121611/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-5769959199/10000000000) := sin_encl2 _ (3855/1024) (iadd (-2950121611/5000000000) (-5769959199/10000000000) (imul_py (-2917597403/5000000000) (-1167001523/2000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-2032763/312500000) (2032763/312500000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-758355303/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-295941931/2000000000) := imul_px (-758355303/5000000000) (-295941931/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-219129687/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-528726363/5000000000) := imul_px (-219129687/2000000000) (-528726363/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-921547197/250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8963161201/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (27571184993/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2863262751/1000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (3978389/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (3995499/1048576) := imul_nn (3978389/1048576) (3995499/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7787/2048) (8555/1048576) (by norm_num) hx30
  have hc30 : (-993247331/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-980698389/1250000000) := cos_encl2 _ (7787/2048) (isub (-993247331/1250000000) (-980698389/1250000000) (imul_py (-7895914277/10000000000) (-7895651483/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-50064371/10000000000) (50064371/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1240149921/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3035852419/5000000000) := sin_encl2 _ (7787/2048) (iadd (-1240149921/2000000000) (-3035852419/5000000000) (imul_py (-6136329337/10000000000) (-3068062553/5000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-16105067/2500000000) (16105067/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-725365871/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1413495469/10000000000) := imul_px (-725365871/5000000000) (-1413495469/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-283024429/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1093905039/10000000000) := imul_px (-283024429/2500000000) (-1093905039/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19156309811/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37266140273/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (26439087277/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (27538722471/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2008335/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2017009/524288) := imul_nn (2008335/524288) (2017009/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (3931/1024) (4337/524288) (by norm_num) hx31
  have hc31 : (-7719069533/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3806285469/5000000000) := cos_encl2 _ (3931/1024) (isub (-7719069533/10000000000) (-3806285469/5000000000) (imul_py (-7665951379/10000000000) (-1916422273/2500000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-26559077/5000000000) (26559077/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3242360759/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6357673693/10000000000) := sin_encl2 _ (3931/1024) (iadd (-3242360759/5000000000) (-6357673693/10000000000) (imul_py (-6421307457/10000000000) (-3210543877/5000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-63414061/10000000000) (63414061/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-34659669/250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-33725973/250000000) := imul_px (-34659669/250000000) (-33725973/250000000) hp31 hc31 (by norm_num)
  have hi31 : (-1164691161/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1126656069/10000000000) := imul_px (-1164691161/10000000000) (-1126656069/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19849503191/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38615179193/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (6318599029/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (13206033201/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2027063/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2035657/524288) := imul_nn (2027063/524288) (2035657/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (7935/2048) (4297/524288) (by norm_num) hx32
  have hc32 : (-3743539903/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3688581231/5000000000) := cos_encl2 _ (7935/2048) (isub (-3743539903/5000000000) (-3688581231/5000000000) (imul_py (-1486449189/2000000000) (-7431996323/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-54833861/10000000000) (54833861/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-6751333809/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-414330097/625000000) := sin_encl2 _ (7935/2048) (iadd (-6751333809/10000000000) (-414330097/625000000) (imul_py (-3345210017/5000000000) (-6690195327/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-2436551/400000000) (2436551/400000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1323542207/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1286572969/10000000000) := imul_px (-1323542207/10000000000) (-1286572969/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-238695873/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-14451787/125000000) := imul_px (-238695873/2000000000) (-14451787/125000000) hp32 hs32 (by norm_num)
  have hS32 : (-41022548589/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19950876081/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (24080916751/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (12627961721/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (1022569/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1026967/262144) := imul_nn (1022569/262144) (1026967/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4003/1024) (2199/262144) (by norm_num) hx33
  have hc33 : (-1813533311/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7137380153/10000000000) := cos_encl2 _ (4003/1024) (isub (-1813533311/2500000000) (-7137380153/10000000000) (imul_py (-899485411/1250000000) (-7195630109/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-14562489/2500000000) (14562489/2500000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7004372003/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3441701037/5000000000) := sin_encl2 _ (4003/1024) (iadd (-7004372003/10000000000) (-3441701037/5000000000) (imul_py (-6944009197/10000000000) (-86797061/125000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-30181403/5000000000) (30181403/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1262783621/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1225603041/10000000000) := imul_px (-1262783621/10000000000) (-1225603041/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1219305731/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1181990917/10000000000) := imul_px (-1219305731/10000000000) (-1181990917/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-4228533221/1000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41127355203/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (1143080551/500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (962957301/400000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2062599/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2071289/524288) := imul_nn (2062599/524288) (2071289/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4037/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1404178531/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3450830809/5000000000) := cos_encl2 _ (4037/1024) (isub (-1404178531/2000000000) (-3450830809/5000000000) (imul_py (-6961396667/10000000000) (-3480578803/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-14873997/2500000000) (14873997/2500000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7236755847/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7121125137/10000000000) := sin_encl2 _ (4037/1024) (iadd (-7236755847/10000000000) (-7121125137/10000000000) (imul_py (-89738297/125000000) (-897352153/1250000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-57692087/10000000000) (57692087/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-48162963/400000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1167431659/10000000000) := imul_px (-48162963/400000000) (-1167431659/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-248218867/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1204554409/10000000000) := imul_px (-248218867/2000000000) (-1204554409/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-8697881257/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-21147393431/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (4324103337/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (5717344529/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (519847/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (522073/131072) := imul_nn (519847/131072) (522073/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2035/512) (1113/131072) (by norm_num) hx35
  have hc35 : (-1697324937/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-3331694463/5000000000) := cos_encl2 _ (2035/512) (isub (-1697324937/2500000000) (-3331694463/5000000000) (imul_py (-840808199/1250000000) (-3363111541/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-15708539/2500000000) (15708539/2500000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1491351423/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-7342254553/10000000000) := sin_encl2 _ (2035/512) (iadd (-1491351423/2000000000) (-7342254553/10000000000) (imul_py (-924954903/1250000000) (-1849843111/2500000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-57117891/10000000000) (57117891/10000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1147602289/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1110782999/10000000000) := imul_px (-1147602289/10000000000) (-1110782999/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1260423291/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-611974749/5000000000) := imul_px (-1260423291/10000000000) (-611974749/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-22318504287/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43405569861/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (10180046697/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (10822714309/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4192063/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4209857/1048576) := imul_nn (4192063/1048576) (4209857/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8205/2048) (8897/1048576) (by norm_num) hx36
  have hc36 : (-6552829859/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-3211733919/5000000000) := cos_encl2 _ (8205/2048) (isub (-6552829859/10000000000) (-3211733919/5000000000) (imul_py (-3244132813/5000000000) (-6488032071/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-64564233/10000000000) (64564233/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-1916103789/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-944254681/1250000000) := sin_encl2 _ (8205/2048) (iadd (-1916103789/2500000000) (-944254681/1250000000) (imul_py (-7609363257/10000000000) (-7609089347/10000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-55051899/10000000000) (55051899/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-546069611/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-211139047/2000000000) := imul_px (-546069611/5000000000) (-211139047/2000000000) hp36 hc36 (by norm_num)
  have hi36 : (-159675449/1250000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1241504051/10000000000) := imul_px (-159675449/1250000000) (-1241504051/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11432286949/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-5557658137/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (9541344901/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (20403924567/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4224115/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4242317/1048576) := imul_nn (4224115/1048576) (4242317/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2067/512) (9101/1048576) (by norm_num) hx37
  have hc37 : (-789862657/1250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-6183174931/10000000000) := cos_encl2 _ (2067/512) (isub (-789862657/1250000000) (-6183174931/10000000000) (imul_py (-3125577911/5000000000) (-1250184073/2000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-33872717/5000000000) (33872717/5000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-392978909/500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-242211617/312500000) := sin_encl2 _ (2067/512) (iadd (-392978909/500000000) (-242211617/312500000) (imul_py (-195133049/250000000) (-1951256991/2500000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-2712811/500000000) (2712811/500000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-1038821977/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-1002269543/10000000000) := imul_px (-1038821977/10000000000) (-1002269543/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1292107949/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1256371127/10000000000) := imul_px (-1292107949/10000000000) (-1256371127/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-46767969773/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-45463534639/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (17790581853/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (119672209/62500000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (265957/65536) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (267099/65536) := imul_nn (265957/65536) (267099/65536) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8329/2048) (571/65536) (by norm_num) hx38
  have hc38 : (-6085532597/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1486527161/2500000000) := cos_encl2 _ (8329/2048) (isub (-6085532597/10000000000) (-1486527161/2500000000) (imul_py (-751991849/1250000000) (-6015706449/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-13919561/2000000000) (13919561/2000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8040439521/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-7935305429/10000000000) := sin_encl2 _ (8329/2048) (iadd (-8040439521/10000000000) (-7935305429/10000000000) (imul_py (-7988024073/10000000000) (-7987720877/10000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-6551931/1250000000) (6551931/1250000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-987204537/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-475487993/5000000000) := imul_px (-987204537/10000000000) (-475487993/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-130433257/1000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1269113189/10000000000) := imul_px (-130433257/1000000000) (-1269113189/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-4775517431/1000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-74263217/16000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (16486249283/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (17878440251/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4285605/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4303707/1048576) := imul_nn (4285605/1048576) (4303707/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2097/512) (9051/1048576) (by norm_num) hx39
  have hc39 : (-182930127/312500000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-35704461/62500000) := cos_encl2 _ (2097/512) (isub (-182930127/312500000) (-35704461/62500000) (imul_py (-5783346637/10000000000) (-5783131187/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-70417427/10000000000) (70417427/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8207916331/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4053886059/5000000000) := sin_encl2 _ (2097/512) (iadd (-8207916331/10000000000) (-4053886059/5000000000) (imul_py (-8157996181/10000000000) (-2039423067/2500000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-998403/200000000) (998403/200000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-468676631/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-225441921/2500000000) := imul_px (-468676631/5000000000) (-225441921/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-328579913/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-639917139/5000000000) := imul_px (-328579913/2500000000) (-639917139/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-12173131893/2500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-47316278309/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (15171929631/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (16598605973/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (539407/131072) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (541681/131072) := imul_nn (539407/131072) (541681/131072) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4223/1024) (1137/131072) (by norm_num) hx40
  have hc40 : (-5622181181/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-5477652871/10000000000) := cos_encl2 _ (4223/1024) (isub (-5622181181/10000000000) (-5477652871/10000000000) (imul_py (-1110004287/2000000000) (-5549812617/10000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-36079873/5000000000) (36079873/5000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-8366633507/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4135015927/5000000000) := sin_encl2 _ (4223/1024) (iadd (-8366633507/10000000000) (-4135015927/5000000000) (imul_py (-8318489171/10000000000) (-831817619/1000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-3009021/625000000) (3009021/625000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-444472823/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-853701631/10000000000) := imul_px (-444472823/5000000000) (-853701631/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-52915281/400000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1288898703/10000000000) := imul_px (-52915281/400000000) (-1288898703/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-24790736609/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-2408498997/500000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (6924523803/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1530970727/1000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4344201/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4362871/1048576) := imul_nn (4344201/1048576) (4362871/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8503/2048) (9335/1048576) (by norm_num) hx41
  have hc41 : (-673972937/1250000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-5240768683/10000000000) := cos_encl2 _ (8503/2048) (isub (-673972937/1250000000) (-5240768683/10000000000) (imul_py (-1329095357/2500000000) (-5316170751/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-18850517/2500000000) (18850517/2500000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2129261329/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-8422050977/10000000000) := sin_encl2 _ (8503/2048) (iadd (-2129261329/2500000000) (-8422050977/10000000000) (imul_py (-1693943193/2000000000) (-1058672541/1250000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-47329351/10000000000) (47329351/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-33682231/400000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-201670629/2500000000) := imul_px (-33682231/400000000) (-201670629/2500000000) hp41 hc41 (by norm_num)
  have hi41 : (-266028011/2000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-324089923/2500000000) := imul_px (-266028011/2000000000) (-324089923/2500000000) hp41 hs41 (by norm_num)
  have hS41 : (-50423528993/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-6122082807/1250000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (12518907551/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (7006673789/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have e1 := imul_nx (1214850807/500000000) (25211764497/10000000000) hM hS41 (by norm_num)
  have e2 := imul_nn (3491601559/2500000000) (15699328459/10000000000) hT hI41 (by norm_num)
  have e3 := icmul (-1380971471/400000000) (-8268495789/2500000000) (((41:ℕ)):ℝ) (by positivity) hr41 (by norm_num)
  have hPR : (3739135601/10000000000) ≤ PRe 41 σ t ∧ PRe 41 σ t ≤ (39185549/50000000) := iadd (3739135601/10000000000) (39185549/50000000) (iadd (4782927797/1250000000) (10227773239/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2259604393/400000000) (-13659897263/2500000000) hT hS41 (by norm_num)
  have f2 := imul_py (-7006673789/10000000000) (-388159487/625000000) hM hI41 (by norm_num)
  have f3 := icmul (-10907148451/2000000000) (-13287686843/2500000000) (((41:ℕ)):ℝ) (by positivity) hi41 (by norm_num)
  have hPI : (2871189339/10000000000) ≤ PIm 41 σ t ∧ PIm 41 σ t ≤ (431426687/625000000) := isub (2871189339/10000000000) (431426687/625000000) (isub (-50279558033/10000000000) (-47632915263/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3739135601/10000000000)^2 ≤ PRe 41 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2871189339/10000000000)^2 ≤ PIm 41 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 41 σ t (1/2) (129/256) (717/640) (2620163/16777216) (3739135601/10000000000) (2871189339/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp41.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨25, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp120 rp121 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2508421751/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5046631323/10000000000) := imul_nn (2508421751/5000000000) (5046631323/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4912283089/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (197685217/400000000) := imul_nn (4912283089/10000000000) (197685217/400000000) hp2 hs2 (by norm_num)
  have hS2 : (7508421751/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15046631323/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4912283089/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (197685217/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp122 rp123 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1908972021/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1947097311/10000000000) := imul_nn (1908972021/10000000000) (1947097311/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5385838149/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (33873103/62500000) := imul_nn (5385838149/10000000000) (33873103/62500000) hp3 hs3 (by norm_num)
  have hS3 : (16925815523/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8496864317/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5149060619/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2072365381/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (43802943/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (7542829/625000000) := imul_nn (43802943/5000000000) (7542829/625000000) hp4 hc4 (by norm_num)
  have hi4 : (988936433/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2486122557/5000000000) := imul_nn (988936433/2000000000) (2486122557/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17013421409/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8557206949/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15242803403/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15334072019/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp126 rp127 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1023148923/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-492070617/5000000000) := imul_px (-1023148923/10000000000) (-492070617/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (537203023/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (270774287/625000000) := imul_nn (537203023/1250000000) (270774287/625000000) hp5 hs5 (by norm_num)
  have hS5 : (7995136243/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2016284083/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19540427587/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19666460611/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp128 rp129 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-857029229/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1669907261/10000000000) := imul_px (-857029229/5000000000) (-1669907261/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (912052077/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3688815561/10000000000) := imul_nn (912052077/2500000000) (3688815561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3569053507/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14460365403/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4637727179/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5838819043/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-429300249/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2101215933/10000000000) := imul_px (-429300249/2000000000) (-2101215933/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3052874297/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3096394063/10000000000) := imul_nn (3052874297/10000000000) (3096394063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12129712783/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1235914947/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1640094387/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5290334047/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-60326299/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2368555521/10000000000) := imul_px (-60326299/250000000) (-2368555521/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (631047489/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (642105493/2500000000) := imul_nn (631047489/2500000000) (642105493/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (9716660823/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9990593949/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7191425037/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29020092207/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp134 rp135 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-514048527/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2526408339/10000000000) := imul_px (-514048527/2000000000) (-2526408339/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2059754459/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2104489931/10000000000) := imul_nn (2059754459/10000000000) (2104489931/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1786604547/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (746418561/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30825454607/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15562291069/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2652010671/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-522040681/2000000000) := imul_px (-2652010671/10000000000) (-522040681/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1655007223/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (84925929/500000000) := imul_nn (1655007223/10000000000) (84925929/500000000) hp10 hs10 (by norm_num)
  have hS10 : (4494407517/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (970796441/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3248046183/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16411550359/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp138 rp139 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2682891809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2642752503/10000000000) := imul_px (-2682891809/10000000000) (-2642752503/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1300967673/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1343886021/10000000000) := imul_nn (1300967673/10000000000) (1343886021/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (452878927/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1105614851/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33781429503/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34166986739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp140 rp141 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1338971563/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2639853981/10000000000) := imul_px (-1338971563/5000000000) (-2639853981/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (198266389/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1033299401/10000000000) := imul_nn (198266389/2000000000) (1033299401/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-433213709/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-428624279/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4346595181/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1760014307/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-662013849/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-81642237/312500000) := imul_px (-662013849/2500000000) (-81642237/312500000) hp13 hc13 (by norm_num)
  have hi13 : (89904631/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (379517857/5000000000) := imul_nn (89904631/1250000000) (379517857/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1757241407/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3041175863/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1109124953/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17979660927/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1300054283/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2567037511/10000000000) := imul_px (-1300054283/5000000000) (-2567037511/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (96328861/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (64969143/1250000000) := imul_nn (96328861/2000000000) (64969143/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-305729569/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2804106687/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35973642801/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18239537499/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1270032229/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2509522371/10000000000) := imul_px (-1270032229/5000000000) (-2509522371/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (135903401/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (76949519/2500000000) := imul_nn (135903401/5000000000) (76949519/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-4327327919/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1623547149/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36245449603/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18393436537/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16 : (3243301/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3257051/1048576) := imul_nn (3243301/1048576) (3257051/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1587/512) (6875/1048576) (by norm_num) hx16
  have hc16 : (-4996970073/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1997644347/2000000000) := cos_encl2 _ (1587/512) (isub (-4996970073/5000000000) (-1997644347/2000000000) (imul_py (-2497797079/2500000000) (-1998194713/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-275183/1000000000) (275183/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (177096553/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (485216801/10000000000) := sin_encl2 _ (1587/512) (iadd (177096553/5000000000) (485216801/10000000000) (imul_nn (209850221/5000000000) (83941893/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8188417/1250000000) (8188417/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2471573169/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2443547069/10000000000) := imul_px (-2471573169/10000000000) (-2443547069/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (21662703/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (149997/12500000) := imul_nn (21662703/2500000000) (149997/12500000) hp16 hs16 (by norm_num)
  have hS16 : (-11126229007/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5280641407/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7266420083/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18453435337/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp150 rp151 h1 h2
  have hx17 : (1657171/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1664173/524288) := imul_nn (1657171/524288) (1664173/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6487/2048) (3501/524288) (by norm_num) hx17
  have hc17 : (-156224653/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4997348957/5000000000) := cos_encl2 _ (6487/2048) (isub (-156224653/156250000) (-4997348957/5000000000) (imul_py (-9996649293/10000000000) (-9996426413/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-1728499/10000000000) (1728499/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-162801569/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-192089563/10000000000) := sin_encl2 _ (6487/2048) (iadd (-162801569/5000000000) (-192089563/10000000000) (imul_py (-258849237/10000000000) (-32355433/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-66753901/10000000000) (66753901/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2398274647/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-148187681/625000000) := imul_px (-2398274647/10000000000) (-148187681/625000000) hp17 hc17 (by norm_num)
  have hi17 : (-15620249/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-45568651/10000000000) := imul_px (-15620249/2000000000) (-45568651/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-6762251827/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1293228571/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3625399917/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (36861302023/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp152 rp153 h1 h2
  have hx18 : (3381207/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3395625/1048576) := imul_nn (3381207/1048576) (3395625/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3309/1024) (7209/1048576) (by norm_num) hx18
  have hc18 : (-9965828747/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1244156897/1250000000) := cos_encl2 _ (3309/1024) (isub (-9965828747/10000000000) (-1244156897/1250000000) (imul_py (-9959659651/10000000000) (-622464017/625000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-771137/1250000000) (771137/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-241447769/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-414411893/5000000000) := sin_encl2 _ (3309/1024) (iadd (-241447769/2500000000) (-414411893/5000000000) (imul_py (-179463607/2000000000) (-897296827/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68473041/10000000000) (68473041/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-464519611/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2293621801/10000000000) := imul_px (-464519611/2000000000) (-2293621801/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-225083587/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-95496813/5000000000) := imul_px (-225083587/10000000000) (-95496813/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15847101709/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15225907511/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (36028915583/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (36670308397/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp154 rp155 h1 h2
  have hx19 : (430557/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (432419/131072) := imul_nn (430557/131072) (432419/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3371/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-1979551107/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9876220921/10000000000) := cos_encl2 _ (3371/1024) (isub (-1979551107/2000000000) (-9876220921/10000000000) (imul_py (-1977422587/2000000000) (-9886863521/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-53213/50000000) (53213/50000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1568559513/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-357016513/2500000000) := sin_encl2 _ (3371/1024) (iadd (-1568559513/10000000000) (-357016513/2500000000) (imul_py (-749165841/5000000000) (-1498293883/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-70227831/10000000000) (70227831/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-448947019/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1107116763/5000000000) := imul_px (-448947019/2000000000) (-1107116763/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-88934319/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-32017021/1000000000) := imul_px (-88934319/2500000000) (-32017021/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4522959201/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17440141037/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (35673178307/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (36350138187/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp156 rp157 h1 h2
  have hx20 : (3504431/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3519185/1048576) := imul_nn (3504431/1048576) (3519185/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6859/2048) (7377/1048576) (by norm_num) hx20
  have hc20 : (-1224990883/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4885346867/5000000000) := cos_encl2 _ (6859/2048) (isub (-1224990883/1250000000) (-4885346867/5000000000) (imul_py (-4892715741/5000000000) (-2446297329/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-7247791/5000000000) (7247791/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2129263047/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-398305207/2000000000) := sin_encl2 _ (6859/2048) (iadd (-2129263047/10000000000) (-398305207/2000000000) (imul_py (-2060420037/10000000000) (-412073809/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-6884301/1000000000) (6884301/1000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2165838359/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2134252647/10000000000) := imul_px (-2165838359/10000000000) (-2134252647/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-47057897/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-435017187/10000000000) := imul_px (-47057897/1000000000) (-435017187/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20257675163/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-4893598421/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (35202599337/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (35915121/10000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp158 rp159 h1 h2
  have hx21 : (3561535/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3576769/1048576) := imul_nn (3561535/1048576) (3576769/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (6971/2048) (7617/1048576) (by norm_num) hx21
  have hc21 : (-4838504753/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9639094291/10000000000) := cos_encl2 _ (6971/2048) (isub (-4838504753/5000000000) (-9639094291/10000000000) (imul_py (-9658179309/10000000000) (-1207240561/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-18830197/10000000000) (18830197/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-532474431/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2521987079/10000000000) := sin_encl2 _ (6971/2048) (iadd (-532474431/2000000000) (-2521987079/10000000000) (imul_py (-1296106907/5000000000) (-129607271/500000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-70158341/10000000000) (70158341/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-521683277/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1026990419/5000000000) := imul_px (-521683277/2500000000) (-1026990419/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-287054597/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-4299253/80000000) := imul_px (-287054597/5000000000) (-4299253/80000000) hp21 hs21 (by norm_num)
  have hS21 : (-22344408271/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-10814187261/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (34628490143/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (56604343/16000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp160 rp161 h1 h2
  have hx22 : (3615699/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3631149/1048576) := imul_nn (3615699/1048576) (3631149/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7077/2048) (7725/1048576) (by norm_num) hx22
  have hc22 : (-2383472741/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-474406373/500000000) := cos_encl2 _ (7077/2048) (isub (-2383472741/2500000000) (-474406373/500000000) (imul_py (-4755569133/5000000000) (-4755440079/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-11376349/5000000000) (11376349/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3158475391/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-754562979/2500000000) := sin_encl2 _ (7077/2048) (iadd (-3158475391/10000000000) (-754562979/2500000000) (imul_py (-77210139/250000000) (-3088321747/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-70069831/10000000000) (70069831/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-251029851/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-394921919/2000000000) := imul_px (-251029851/1250000000) (-394921919/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-41581743/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-39258729/625000000) := imul_px (-41581743/625000000) (-39258729/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-24352647079/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23602984117/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6792636451/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (34749574711/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp162 rp163 h1 h2
  have hx23 : (458491/131072) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (460421/131072) := imul_nn (458491/131072) (460421/131072) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7179/2048) (965/131072) (by norm_num) hx23
  have hc23 : (-9371786873/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9319141821/10000000000) := cos_encl2 _ (7179/2048) (isub (-9371786873/10000000000) (-9319141821/10000000000) (imul_py (-9345590991/10000000000) (-9345337703/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-13097941/5000000000) (13097941/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-3626885063/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-109036791/312500000) := sin_encl2 _ (7179/2048) (iadd (-3626885063/10000000000) (-109036791/312500000) (imul_py (-889519851/2500000000) (-3557982971/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-68805659/10000000000) (68805659/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-241295687/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1896152377/10000000000) := imul_px (-241295687/1250000000) (-1896152377/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-747052177/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-709937887/10000000000) := imul_px (-747052177/10000000000) (-709937887/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1051320503/400000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12749568247/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (16608065039/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (4254954603/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp164 rp165 h1 h2
  have hx24 : (3717259/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3733365/1048576) := imul_nn (3717259/1048576) (3733365/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1819/512) (8053/1048576) (by norm_num) hx24
  have hc24 : (-1839468919/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-228392189/250000000) := cos_encl2 _ (1819/512) (isub (-1839468919/2000000000) (-228392189/250000000) (imul_py (-2291662811/2500000000) (-9166380911/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-30693351/10000000000) (30693351/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-406696097/1000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-3926044457/10000000000) := sin_encl2 _ (1819/512) (iadd (-406696097/1000000000) (-3926044457/10000000000) (imul_py (-799312329/2000000000) (-1998221891/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-2815973/400000000) (2815973/400000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1854239083/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-454770681/2500000000) := imul_px (-1854239083/10000000000) (-454770681/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-12811303/156250000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-781747361/10000000000) := imul_px (-12811303/156250000) (-781747361/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14068625829/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13659109609/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (16198103343/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (33257889463/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp166 rp167 h1 h2
  have hx25 : (3765497/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3781383/1048576) := imul_nn (3765497/1048576) (3781383/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3685/1024) (7943/1048576) (by norm_num) hx25
  have hc25 : (-225176351/250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-893994023/1000000000) := cos_encl2 _ (3685/1024) (isub (-225176351/250000000) (-893994023/1000000000) (imul_py (-1794725173/2000000000) (-1794673681/2000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-1337127/400000000) (1337127/400000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4480915463/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-434483779/1000000000) := sin_encl2 _ (3685/1024) (iadd (-4480915463/10000000000) (-434483779/1000000000) (imul_py (-1103234983/2500000000) (-4412813321/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67975531/10000000000) (67975531/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-222362911/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1743584019/10000000000) := imul_px (-222362911/1250000000) (-1743584019/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-221246459/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-847387067/10000000000) := imul_px (-221246459/2500000000) (-847387067/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14958077473/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29061803237/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (630224417/200000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (8102625599/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_nx (357596407/250000000) (14841217493/10000000000) hM hS25 (by norm_num)
  have e2 := imul_nn (219716911/62500000) (18154945483/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (-222362911/50000000) (-1743584019/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (15581187/31250000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (472594249/625000000) := iadd (15581187/31250000) (472594249/625000000) (iadd (1236464051/250000000) (51151108459/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16757721169/5000000000) (-8105518559/2500000000) hT hS25 (by norm_num)
  have f2 := imul_py (-8039323837/5000000000) (-3877357253/2500000000) hM hI25 (by norm_num)
  have f3 := icmul (-221246459/100000000) (-847387067/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (3178663349/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (2890609669/5000000000) := isub (3178663349/10000000000) (2890609669/5000000000) (isub (-9003006663/5000000000) (-8171713281/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (15581187/31250000)^2 ≤ PRe 25 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3178663349/10000000000)^2 ≤ PIm 25 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 25 σ t (129/256) (65/128) (717/640) (3313519/16777216) (15581187/31250000) (3178663349/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt168.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt168.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt168.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt168.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2506414461/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1261024873/2500000000) := imul_nn (2506414461/5000000000) (1261024873/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4942116897/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (497344751/1000000000) := imul_nn (4942116897/10000000000) (497344751/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7506414461/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3761024873/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4942116897/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (497344751/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt169.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt169.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt169.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt169.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (472216999/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1925439779/10000000000) := imul_nn (472216999/2500000000) (1925439779/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (677458897/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5452978509/10000000000) := imul_nn (677458897/1250000000) (5452978509/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8450848459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16969539271/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10361788073/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10426426019/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (55768803/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (90362547/10000000000) := imul_nn (55768803/10000000000) (90362547/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4972183331/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4999716179/10000000000) := imul_nn (4972183331/10000000000) (4999716179/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16957465721/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8529950909/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3833492851/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7713071099/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt171.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-265568567/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1021231239/10000000000) := imul_px (-265568567/2500000000) (-1021231239/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (539614699/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1088123501/2500000000) := imul_nn (539614699/1250000000) (1088123501/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (15895191453/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16038670579/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4912722249/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9889318101/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt172.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt172.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt172.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt172.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1373829/7812500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-214254643/1250000000) := imul_px (-1373829/7812500) (-214254643/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1829323553/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3699675459/10000000000) := imul_nn (1829323553/5000000000) (3699675459/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14136690333/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2864926687/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11654768051/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23478311661/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2191062389/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2146361121/10000000000) := imul_px (-2191062389/10000000000) (-2146361121/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1528230221/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (24216837/78125000) := imul_nn (1528230221/5000000000) (24216837/78125000) hp7 hs7 (by norm_num)
  have hS7 : (1493203493/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6089136157/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (51496087/19531250) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26578066797/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt174.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt174.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt174.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt174.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2457624033/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1206443647/5000000000) := imul_px (-2457624033/10000000000) (-1206443647/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2521135857/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (513138513/2000000000) := imul_nn (2521135857/10000000000) (513138513/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (9488003911/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (488269251/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28887132401/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14571879681/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt175.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt175.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt175.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt175.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2613652401/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1284862603/5000000000) := imul_px (-2613652401/10000000000) (-1284862603/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (205116437/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (209604567/1000000000) := imul_nn (205116437/1000000000) (209604567/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (687435151/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3597829907/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30938296771/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3904975629/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt176.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt176.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt176.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt176.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1347000469/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1325898771/5000000000) := imul_px (-1347000469/5000000000) (-1325898771/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (410311103/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (421337677/2500000000) := imul_nn (410311103/2500000000) (421337677/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1045087643/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8874731/19531250) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32579541183/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1646257787/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-27228679/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-536506897/2000000000) := imul_px (-27228679/100000000) (-536506897/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (320743379/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (663116341/5000000000) := imul_nn (320743379/2500000000) (663116341/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (91092667/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1861327787/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33862514699/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17125694211/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt178.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt178.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt178.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt178.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-271565277/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-535519857/2000000000) := imul_px (-271565277/1000000000) (-535519857/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (60608853/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (101157323/1000000000) := imul_nn (60608853/625000000) (101157323/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-629085049/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-408135749/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34832256347/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8815740413/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt179.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt179.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt179.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt179.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2683149799/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-264755849/1000000000) := imul_px (-2683149799/10000000000) (-264755849/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (347674189/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (735442011/10000000000) := imul_nn (347674189/5000000000) (735442011/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3941319897/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-865957497/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1421104189/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35998403663/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt180.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt180.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt180.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt180.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2633056431/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2600052371/10000000000) := imul_px (-2633056431/10000000000) (-2600052371/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (453725093/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (245845269/5000000000) := imul_nn (453725093/10000000000) (245845269/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-821797041/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6063882359/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17990664909/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36490094201/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt181.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt181.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-642598461/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2539913333/10000000000) := imul_px (-642598461/2500000000) (-2539913333/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (121216157/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (55700713/2000000000) := imul_nn (121216157/5000000000) (55700713/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2286192543/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2150948923/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9055940533/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18384298883/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1628525/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1635475/524288) := imul_nn (1628525/524288) (1635475/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6375/2048) (3475/524288) (by norm_num) hx16
  have hc16 : (-1249720221/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9993725023/10000000000) := cos_encl2 _ (6375/2048) (isub (-1249720221/1250000000) (-9993725023/10000000000) (imul_py (-4997926589/5000000000) (-9995633613/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-190859/1000000000) (190859/1000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (27712229/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (354209919/10000000000) := sin_encl2 _ (6375/2048) (iadd (27712229/1250000000) (354209919/10000000000) (imul_nn (35993839/1250000000) (287957039/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_nx (-828161/125000000) (828161/125000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1249720817/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-617879247/2500000000) := imul_px (-1249720817/5000000000) (-617879247/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (54827399/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (44276261/5000000000) := imul_nn (54827399/10000000000) (44276261/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5822105903/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-276882817/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36278589531/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2303571893/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3328141/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3342195/1048576) := imul_nn (3328141/1048576) (3342195/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3257/1024) (7027/1048576) (by norm_num) hx17
  have hc17 : (-9994985789/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1248690753/1250000000) := cos_encl2 _ (3257/1024) (isub (-9994985789/10000000000) (-1248690753/1250000000) (imul_py (-312261503/312500000) (-9992143717/10000000000) pt183.1 hd17.1 (by norm_num)) (imul_nx (-2617693/10000000000) (2617693/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-228789119/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-64728473/2000000000) := sin_encl2 _ (3257/1024) (iadd (-228789119/5000000000) (-64728473/2000000000) (imul_py (-12206709/312500000) (-78121183/2000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-1339271/200000000) (1339271/200000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1212070787/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2396148427/10000000000) := imul_px (-1212070787/5000000000) (-2396148427/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-110979091/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-9703853/1250000000) := imul_px (-110979091/10000000000) (-9703853/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-703417669/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13471461107/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (904190261/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4597439933/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1697707/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1705045/524288) := imul_nn (1697707/524288) (1705045/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3323/1024) (3669/524288) (by norm_num) hx18
  have hc18 : (-398147719/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1242373233/1250000000) := cos_encl2 _ (3323/1024) (isub (-398147719/400000000) (-1242373233/1250000000) (imul_py (-9946461197/10000000000) (-4973108821/5000000000) pt184.1 hd18.1 (by norm_num)) (imul_nx (-3615889/5000000000) (3615889/5000000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1103003107/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-963765893/10000000000) := sin_encl2 _ (3323/1024) (iadd (-1103003107/10000000000) (-963765893/10000000000) (imul_py (-1033397153/10000000000) (-1033371847/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-34802977/5000000000) (34802977/5000000000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1173054639/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-289542399/1250000000) := imul_px (-1173054639/5000000000) (-289542399/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-10399219/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-224611317/10000000000) := imul_px (-10399219/400000000) (-224611317/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8207231329/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15787800299/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7181525993/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (36554908147/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3458929/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3473551/1048576) := imul_nn (3458929/1048576) (3473551/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3385/1024) (7311/1048576) (by norm_num) hx19
  have hc19 : (-197541857/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9854076413/10000000000) := cos_encl2 _ (3385/1024) (isub (-197541857/200000000) (-9854076413/10000000000) (imul_py (-9865704533/10000000000) (-986546473/1000000000) pt185.1 hd19.1 (by norm_num)) (imul_nx (-11388317/10000000000) (11388317/10000000000) pt185.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1702149591/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-195567041/1250000000) := sin_encl2 _ (3385/1024) (iadd (-1702149591/10000000000) (-195567041/1250000000) (imul_py (-1633362811/10000000000) (-408330777/2500000000) pt185.2 hd19.1 (by norm_num)) (imul_nx (-3439339/500000000) (3439339/500000000) pt185.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1132981041/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2234826067/10000000000) := imul_px (-1132981041/5000000000) (-2234826067/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-39050017/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-354824381/10000000000) := imul_px (-39050017/1000000000) (-354824381/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-934021237/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9011313183/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (7103425959/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (18100041883/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (219949/65536) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (220883/65536) := imul_nn (219949/65536) (220883/65536) hT hL20 (by norm_num)
  have hd20 := dtrig _ (861/256) (467/65536) (by norm_num) hx20
  have hc20 : (-1954188739/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4869679879/5000000000) := cos_encl2 _ (861/256) (isub (-1954188739/2000000000) (-4869679879/5000000000) (imul_py (-1951055113/2000000000) (-609689243/625000000) pt186.1 hd20.1 (by norm_num)) (imul_nx (-1566813/1000000000) (1566813/1000000000) pt186.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2268286757/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2129201581/10000000000) := sin_encl2 _ (861/256) (iadd (-2268286757/10000000000) (-2129201581/10000000000) (imul_py (-1099386041/5000000000) (-68709883/312500000) pt186.2 hd20.1 (by norm_num)) (imul_nx (-2780587/400000000) (2780587/400000000) pt186.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2184850861/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-134528109/625000000) := imul_px (-2184850861/10000000000) (-134528109/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-507204671/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-470564751/10000000000) := imul_px (-507204671/10000000000) (-470564751/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20865275601/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2017507611/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8752481281/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7145903803/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (894125/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (897875/262144) := imul_nn (894125/262144) (897875/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (875/256) (1875/262144) (by norm_num) hx21
  have hc21 : (-4820011689/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-600046423/625000000) := cos_encl2 _ (875/256) (isub (-4820011689/5000000000) (-600046423/625000000) (imul_py (-4810253059/5000000000) (-2405065007/2500000000) pt187.1 hd21.1 (by norm_num)) (imul_nx (-975863/500000000) (975863/500000000) pt187.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-559504383/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-265982967/1000000000) := sin_encl2 _ (875/256) (iadd (-559504383/2000000000) (-265982967/1000000000) (imul_py (-2728710693/10000000000) (-682160223/2500000000) pt187.2 hd21.1 (by norm_num)) (imul_nx (-34405611/5000000000) (34405611/5000000000) pt187.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2103626897/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1035142111/5000000000) := imul_px (-2103626897/10000000000) (-1035142111/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-305234859/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-573560143/10000000000) := imul_px (-305234859/5000000000) (-573560143/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11484451249/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5561340083/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (17199727703/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (4394494859/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (907787/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (911605/262144) := imul_nn (907787/262144) (911605/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7107/2048) (1909/262144) (by norm_num) hx22
  have hc22 : (-4744190927/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9441125479/10000000000) := cos_encl2 _ (7107/2048) (isub (-4744190927/5000000000) (-9441125479/10000000000) (imul_py (-9464879151/10000000000) (-4732314091/5000000000) pt188.1 hd22.1 (by norm_num)) (imul_nx (-23502703/10000000000) (23502703/10000000000) pt188.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-412039779/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1579190643/5000000000) := sin_encl2 _ (7107/2048) (iadd (-412039779/1250000000) (-1579190643/5000000000) (imul_py (-806848137/2500000000) (-322730697/1000000000) pt188.2 hd22.1 (by norm_num)) (imul_nx (-17231421/2500000000) (17231421/2500000000) pt188.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-50573281/250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1988695677/10000000000) := imul_px (-50573281/250000000) (-1988695677/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-351388953/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-665287123/10000000000) := imul_px (-351388953/5000000000) (-665287123/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12495916869/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24234056009/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (13478671/4000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (34490671749/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (920809/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (924695/262144) := imul_nn (920809/262144) (924695/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7209/2048) (1943/262144) (by norm_num) hx23
  have hc23 : (-4659927023/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4632415247/5000000000) := cos_encl2 _ (7209/2048) (isub (-4659927023/5000000000) (-4632415247/5000000000) (imul_py (-1161558737/1250000000) (-2323053661/2500000000) pt189.1 hd23.1 (by norm_num)) (imul_nx (-547683/200000000) (547683/200000000) pt189.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1881733233/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3625614207/10000000000) := sin_encl2 _ (7209/2048) (iadd (-1881733233/5000000000) (-3625614207/10000000000) (imul_py (-92364777/250000000) (-3694489593/10000000000) pt189.2 hd23.1 (by norm_num)) (imul_nx (-34437693/5000000000) (34437693/5000000000) pt189.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-194332537/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-95416613/500000000) := imul_px (-194332537/1000000000) (-95416613/500000000) hp23 hc23 (by norm_num)
  have hi23 : (-784737597/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-746789329/10000000000) := imul_px (-784737597/10000000000) (-746789329/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-6733789777/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26142388269/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (32911939903/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1687194121/500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (933341/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (937251/262144) := imul_nn (933341/262144) (937251/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7307/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-570996577/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2268504697/2500000000) := cos_encl2 _ (7307/2048) (isub (-570996577/625000000) (-2268504697/2500000000) (imul_py (-2276277153/2500000000) (-569053463/625000000) pt190.1 hd24.1 (by norm_num)) (imul_nx (-1541831/500000000) (1541831/500000000) pt190.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4202755001/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-254177067/625000000) := sin_encl2 _ (7307/2048) (iadd (-4202755001/10000000000) (-254177067/625000000) (imul_py (-413485153/1000000000) (-4134736543/10000000000) pt190.2 hd24.1 (by norm_num)) (imul_nx (-67903471/10000000000) (67903471/10000000000) pt190.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1864868169/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-365874633/2000000000) := imul_px (-1864868169/10000000000) (-365874633/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-171576861/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-409948197/5000000000) := imul_px (-171576861/2000000000) (-409948197/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28800027277/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13985880717/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (16027027799/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (16461993013/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3781319/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3797305/1048576) := imul_nn (3781319/1048576) (3797305/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7401/2048) (7993/1048576) (by norm_num) hx25
  have hc25 : (-1117559137/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8870874133/10000000000) := cos_encl2 _ (7401/2048) (isub (-1117559137/1250000000) (-8870874133/10000000000) (imul_py (-1781160597/2000000000) (-2226386061/2500000000) pt191.1 hd25.1 (by norm_num)) (imul_nx (-34670111/10000000000) (34670111/10000000000) pt191.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4616146891/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-896048377/2000000000) := sin_encl2 _ (7401/2048) (iadd (-4616146891/10000000000) (-896048377/2000000000) (imul_py (-4548260459/10000000000) (-4548128317/10000000000) pt191.2 hd25.1 (by norm_num)) (imul_nx (-2121451/312500000) (2121451/312500000) pt191.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-111756007/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1752004959/10000000000) := imul_px (-111756007/625000000) (-1752004959/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-923230149/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-221212867/2500000000) := imul_px (-923230149/10000000000) (-221212867/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-30588123389/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29723766393/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (31130825449/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (16019567279/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (239211/65536) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (240213/65536) := imul_nn (239211/65536) (240213/65536) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7491/2048) (501/65536) (by norm_num) hx26
  have hc26 : (-4367560893/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1731882641/2000000000) := cos_encl2 _ (7491/2048) (isub (-4367560893/5000000000) (-1731882641/2000000000) (imul_py (-8697394567/10000000000) (-1087142553/1250000000) pt192.1 hd26.1 (by norm_num)) (imul_nx (-37727219/10000000000) (37727219/10000000000) pt192.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2500800147/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4868478953/10000000000) := sin_encl2 _ (7491/2048) (iadd (-2500800147/5000000000) (-4868478953/10000000000) (imul_py (-4935111727/10000000000) (-30843547/62500000) pt192.2 hd26.1 (by norm_num)) (imul_nx (-66488567/10000000000) (66488567/10000000000) pt192.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1713099491/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-419193147/2500000000) := imul_px (-1713099491/10000000000) (-419193147/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-980895187/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-11783899/125000000) := imul_px (-980895187/10000000000) (-11783899/125000000) hp26 hs26 (by norm_num)
  have hS26 : (-201882643/62500000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31400538981/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (15074965131/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (15548211319/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (3871727/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3888145/1048576) := imul_nn (3871727/1048576) (3888145/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3789/1024) (8209/1048576) (by norm_num) hx27
  have hc27 : (-2130364409/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8438213139/10000000000) := cos_encl2 _ (3789/1024) (isub (-2130364409/2500000000) (-8438213139/10000000000) (imul_py (-211999133/250000000) (-1695941091/2000000000) pt193.1 hd27.1 (by norm_num)) (imul_nx (-10373079/2500000000) (10373079/2500000000) pt193.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1073280993/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2616734063/5000000000) := sin_encl2 _ (3789/1024) (iadd (-1073280993/2000000000) (-2616734063/5000000000) (imul_py (-2650008877/5000000000) (-5299855337/10000000000) pt193.2 hd27.1 (by norm_num)) (imul_nx (-66387211/10000000000) (66387211/10000000000) pt193.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1639956443/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1603160387/10000000000) := imul_px (-1639956443/10000000000) (-1603160387/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-206553169/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-198859371/2000000000) := imul_px (-206553169/2000000000) (-198859371/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33941179323/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4125462421/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (29117164417/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (30102125783/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (3914035/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3930829/1048576) := imul_nn (3914035/1048576) (3930829/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7661/2048) (8397/1048576) (by norm_num) hx28
  have hc28 : (-830342447/1000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1642568307/2000000000) := cos_encl2 _ (7661/2048) (isub (-830342447/1000000000) (-1642568307/2000000000) (imul_py (-41291327/50000000) (-1651600121/2000000000) pt194.1 hd28.1 (by norm_num)) (imul_nx (-4515907/1000000000) (4515907/1000000000) pt194.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-2852687209/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2786464583/5000000000) := sin_encl2 _ (7661/2048) (iadd (-2852687209/5000000000) (-2786464583/5000000000) (imul_py (-5639242201/10000000000) (-5639061383/10000000000) pt194.2 hd28.1 (by norm_num)) (imul_nx (-66132217/10000000000) (66132217/10000000000) pt194.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-313840163/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1532008347/10000000000) := imul_px (-313840163/2000000000) (-1532008347/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-539107583/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1039563951/10000000000) := imul_px (-539107583/5000000000) (-1039563951/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17755190069/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-6907141543/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (28038949251/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (3632820229/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (30903/8192) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (31033/8192) := imul_nn (30903/8192) (31033/8192) hT hL29 (by norm_num)
  have hd29 := dtrig _ (3871/1024) (65/8192) (by norm_num) hx29
  have hc29 : (-8076129789/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-62353713/78125000) := cos_encl2 _ (3871/1024) (isub (-8076129789/10000000000) (-62353713/78125000) (imul_py (-250900903/312500000) (-8028576157/10000000000) pt195.1 hd29.1 (by norm_num)) (imul_nx (-47300893/10000000000) (47300893/10000000000) pt195.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-11767721/19531250) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2948737439/5000000000) := sin_encl2 _ (3871/1024) (iadd (-11767721/19531250) (-2948737439/5000000000) (imul_py (-1490341961/2500000000) (-2980590093/5000000000) pt195.2 hd29.1 (by norm_num)) (imul_nx (-15926327/2500000000) (15926327/2500000000) pt195.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-187462589/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-182839709/1250000000) := imul_px (-187462589/1250000000) (-182839709/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-279707197/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-216164471/2000000000) := imul_px (-279707197/2500000000) (-216164471/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-740201617/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35998425387/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (26920120463/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (27981739477/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (499433/131072) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (501527/131072) := imul_nn (499433/131072) (501527/131072) hT hL30 (by norm_num)
  have hd30 := dtrig _ (1955/512) (1047/131072) (by norm_num) hx30
  have hc30 : (-7846043887/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3872870833/5000000000) := cos_encl2 _ (1955/512) (isub (-7846043887/10000000000) (-3872870833/5000000000) (imul_py (-7796017139/10000000000) (-3897884207/5000000000) pt196.1 hd30.1 (by norm_num)) (imul_nx (-12506687/2500000000) (12506687/2500000000) pt196.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1581257681/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3100141059/5000000000) := sin_encl2 _ (1955/512) (iadd (-1581257681/2500000000) (-3100141059/5000000000) (imul_py (-250510253/400000000) (-6262556517/10000000000) pt196.2 hd30.1 (by norm_num)) (imul_nx (-62274399/10000000000) (62274399/10000000000) pt196.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-71624311/500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-697753437/5000000000) := imul_px (-71624311/500000000) (-697753437/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-577394129/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1117070087/10000000000) := imul_px (-577394129/5000000000) (-1117070087/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-3844256707/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37393932261/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (5153066441/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2686466939/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4033583/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4050897/1048576) := imul_nn (4033583/1048576) (4050897/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (7895/2048) (8657/1048576) (by norm_num) hx31
  have hc31 : (-7615519289/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7507207731/10000000000) := cos_encl2 _ (7895/2048) (isub (-7615519289/10000000000) (-7507207731/10000000000) (imul_py (-189037309/250000000) (-378061733/500000000) pt197.1 hd31.1 (by norm_num)) (imul_nx (-54026929/10000000000) (54026929/10000000000) pt197.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3303209761/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3240670881/5000000000) := sin_encl2 _ (7895/2048) (iadd (-3303209761/5000000000) (-3240670881/5000000000) (imul_py (-3271996077/5000000000) (-654376913/1000000000) pt197.2 hd31.1 (by norm_num)) (imul_nx (-7803421/1250000000) (7803421/1250000000) pt197.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-683894287/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-266073459/2000000000) := imul_px (-683894287/5000000000) (-266073459/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1186548783/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-229714307/2000000000) := imul_px (-1186548783/10000000000) (-229714307/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-9952588911/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9681074889/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (12289391711/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5143219571/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4070883/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4088349/1048576) := imul_nn (4070883/1048576) (4088349/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (249/64) (8733/1048576) (by norm_num) hx32
  have hc32 : (-230631001/312500000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1816629077/2500000000) := cos_encl2 _ (249/64) (isub (-230631001/312500000) (-1816629077/2500000000) (imul_py (-1464696233/2000000000) (-292929087/400000000) pt198.1 hd32.1 (by norm_num)) (imul_nx (-56710867/10000000000) (56710867/10000000000) pt198.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1374059471/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6748074881/10000000000) := sin_encl2 _ (249/64) (iadd (-1374059471/2000000000) (-6748074881/10000000000) (imul_py (-6809304197/10000000000) (-6809068039/10000000000) pt198.2 hd32.1 (by norm_num)) (imul_nx (-30496579/5000000000) (30496579/5000000000) pt198.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-652323463/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-633638171/5000000000) := imul_px (-652323463/5000000000) (-633638171/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1214509363/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-23537209/200000000) := imul_px (-1214509363/10000000000) (-23537209/200000000) hp32 hs32 (by norm_num)
  have hS32 : (-4111500257/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19995787949/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (23364274059/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (4907847481/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4107287/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4124649/1048576) := imul_nn (4107287/1048576) (4124649/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8039/2048) (8681/1048576) (by norm_num) hx33
  have hc33 : (-285660161/400000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7024379669/10000000000) := cos_encl2 _ (8039/2048) (isub (-285660161/400000000) (-7024379669/10000000000) (imul_py (-1416612643/2000000000) (-7082820479/10000000000) pt199.1 hd33.1 (by norm_num)) (imul_nx (-5844081/1000000000) (5844081/1000000000) pt199.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7117691621/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3500085259/5000000000) := sin_encl2 _ (8039/2048) (iadd (-7117691621/10000000000) (-3500085259/5000000000) (imul_py (-3529526013/5000000000) (-7058810113/10000000000) pt199.2 hd33.1 (by norm_num)) (imul_nx (-11727919/2000000000) (11727919/2000000000) pt199.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1243177373/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1206199039/10000000000) := imul_px (-1243177373/10000000000) (-1206199039/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-619516081/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-601020969/5000000000) := imul_px (-619516081/5000000000) (-601020969/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-42358179943/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41197774937/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (22125241897/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (23337195467/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4142531/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4160061/1048576) := imul_nn (4142531/1048576) (4160061/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2027/512) (8765/1048576) (by norm_num) hx34
  have hc34 : (-6902226371/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6780052953/10000000000) := cos_encl2 _ (2027/512) (isub (-6902226371/10000000000) (-6780052953/10000000000) (imul_py (-3420629583/5000000000) (-3420510079/5000000000) pt200.1 hd34.1 (by norm_num)) (imul_nx (-12193441/2000000000) (12193441/2000000000) pt200.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-7350824999/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-226131207/312500000) := sin_encl2 _ (2027/512) (iadd (-7350824999/10000000000) (-226131207/312500000) (imul_py (-3646819609/5000000000) (-1458676881/2000000000) pt200.2 hd34.1 (by norm_num)) (imul_nx (-57185781/10000000000) (57185781/10000000000) pt200.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-14796537/125000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-573430639/5000000000) := imul_px (-14796537/125000000) (-573430639/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-157582131/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1224019349/10000000000) := imul_px (-157582131/1250000000) (-1224019349/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-43541902903/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-8468927243/2000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (20864584849/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (11056588059/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (1044029/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1048515/262144) := imul_nn (1044029/262144) (1048515/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4087/1024) (2243/262144) (by norm_num) hx35
  have hc35 : (-3333479739/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-3269098149/5000000000) := cos_encl2 _ (4087/1024) (isub (-3333479739/5000000000) (-3269098149/5000000000) (imul_py (-6602698737/10000000000) (-6602457039/10000000000) pt201.1 hd35.1 (by norm_num)) (imul_nx (-64260741/10000000000) (64260741/10000000000) pt201.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-151335587/200000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1490702843/2000000000) := sin_encl2 _ (4087/1024) (iadd (-151335587/200000000) (-1490702843/2000000000) (imul_py (-7510284243/10000000000) (-3755004661/5000000000) pt201.2 hd35.1 (by norm_num)) (imul_nx (-56495107/10000000000) (56495107/10000000000) pt201.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-281730747/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1089913461/10000000000) := imul_px (-281730747/2500000000) (-1089913461/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-639510231/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-621248209/5000000000) := imul_px (-639510231/5000000000) (-621248209/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-44668825891/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10858637419/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (19585564387/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (208706797/100000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4209445/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4227291/1048576) := imul_nn (4209445/1048576) (4227291/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8239/2048) (8923/1048576) (by norm_num) hx36
  have hc36 : (-6426710573/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-6295159127/10000000000) := cos_encl2 _ (8239/2048) (isub (-6426710573/10000000000) (-6295159127/10000000000) (imul_py (-795131251/1250000000) (-1590204923/2500000000) pt202.1 hd36.1 (by norm_num)) (imul_nx (-13132113/2000000000) (13132113/2000000000) pt202.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-1554031057/2000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-766161547/1000000000) := sin_encl2 _ (8239/2048) (iadd (-1554031057/2000000000) (-766161547/1000000000) (imul_py (-1543205013/2000000000) (-771574569/1000000000) pt202.2 hd36.1 (by norm_num)) (imul_nx (-2706511/500000000) (2706511/500000000) pt202.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-1071119323/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-258651933/2500000000) := imul_px (-1071119323/10000000000) (-258651933/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-647513481/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-125918447/1000000000) := imul_px (-647513481/5000000000) (-125918447/1000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22869972607/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-1389661169/312500000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (731621497/400000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1961149523/1000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4241635/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4259613/1048576) := imul_nn (4241635/1048576) (4259613/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4151/1024) (8989/1048576) (by norm_num) hx37
  have hc37 : (-3094255967/5000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-242108111/400000000) := cos_encl2 _ (4151/1024) (isub (-3094255967/5000000000) (-242108111/400000000) (imul_py (-6120719807/10000000000) (-3060247451/5000000000) pt203.1 hd37.1 (by norm_num)) (imul_nx (-67792127/10000000000) (67792127/10000000000) pt203.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-7960490903/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-7855259623/10000000000) := sin_encl2 _ (4151/1024) (iadd (-7960490903/10000000000) (-7855259623/10000000000) (imul_py (-988502569/1250000000) (-3953864987/5000000000) pt203.2 hd37.1 (by norm_num)) (imul_nx (-52470351/10000000000) (52470351/10000000000) pt203.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-254346521/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-490560247/5000000000) := imul_px (-254346521/2500000000) (-490560247/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-261739583/2000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1273308221/10000000000) := imul_px (-261739583/2000000000) (-1273308221/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-23378665649/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-22725138951/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1698183951/1000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (18338187009/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4273191/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4291545/1048576) := imul_nn (4273191/1048576) (4291545/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2091/512) (9177/1048576) (by norm_num) hx38
  have hc38 : (-2974674271/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2903762021/5000000000) := cos_encl2 _ (2091/512) (isub (-2974674271/5000000000) (-2903762021/5000000000) (imul_py (-293927443/500000000) (-1469580931/2500000000) pt204.1 hd38.1 (by norm_num)) (imul_nx (-35399841/5000000000) (35399841/5000000000) pt204.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8141112271/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8037905873/10000000000) := sin_encl2 _ (2091/512) (iadd (-8141112271/10000000000) (-8037905873/10000000000) (imul_py (-404483199/500000000) (-2022338541/2500000000) pt204.2 hd38.1 (by norm_num)) (imul_nx (-51448291/10000000000) (51448291/10000000000) pt204.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-241278137/2500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-232202951/2500000000) := imul_px (-241278137/2500000000) (-232202951/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-1320663859/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-642761167/5000000000) := imul_px (-1320663859/10000000000) (-642761167/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-23861221923/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-23189544853/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (15661175651/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (682106587/400000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2151719/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2160857/524288) := imul_nn (2151719/524288) (2160857/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8423/2048) (4569/524288) (by norm_num) hx39
  have hc39 : (-1428758803/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-5570930531/10000000000) := cos_encl2 _ (8423/2048) (isub (-1428758803/2500000000) (-5570930531/10000000000) (imul_py (-2821545007/5000000000) (-5642875729/10000000000) pt205.1 hd39.1 (by norm_num)) (imul_nx (-35972599/5000000000) (35972599/5000000000) pt205.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8304814267/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4103072687/5000000000) := sin_encl2 _ (8423/2048) (iadd (-8304814267/10000000000) (-4103072687/5000000000) (imul_py (-4127818283/5000000000) (-330212923/400000000) pt205.2 hd39.1 (by norm_num)) (imul_nx (-49177701/10000000000) (49177701/10000000000) pt205.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-915138847/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-879386809/10000000000) := imul_px (-915138847/10000000000) (-879386809/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1329835753/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1295362769/10000000000) := imul_px (-1329835753/10000000000) (-1295362769/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-48637582693/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-9451695303/2000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (7165669949/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (7878650953/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (1083241/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1087895/262144) := imul_nn (1083241/262144) (1087895/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8481/2048) (2327/262144) (by norm_num) hx40
  have hc40 : (-2740864459/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-5332170483/10000000000) := cos_encl2 _ (8481/2048) (isub (-2740864459/5000000000) (-5332170483/10000000000) (imul_py (-5407056217/10000000000) (-337927699/625000000) pt206.1 hd40.1 (by norm_num)) (imul_nx (-74672701/10000000000) (74672701/10000000000) pt206.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-4230058091/5000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-8363790033/10000000000) := sin_encl2 _ (8481/2048) (iadd (-4230058091/5000000000) (-8363790033/10000000000) (imul_py (-4206059411/5000000000) (-8411787393/10000000000) pt206.2 hd40.1 (by norm_num)) (imul_nx (-599967/125000000) (599967/125000000) pt206.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-34669527/400000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-16620559/200000000) := imul_px (-34669527/400000000) (-16620559/200000000) hp40 hc40 (by norm_num)
  have hi40 : (-668831473/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1303511077/10000000000) := imul_px (-668831473/5000000000) (-1303511077/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-12376080217/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-9617900893/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1624209619/1250000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (14453790829/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (1090551/262144) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (1095177/262144) := imul_nn (1090551/262144) (1095177/262144) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4269/1024) (2313/262144) (by norm_num) hx41
  have hc41 : (-327899273/625000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-5095142373/10000000000) := cos_encl2 _ (4269/1024) (isub (-327899273/625000000) (-5095142373/10000000000) (imul_py (-1292716503/2500000000) (-5170664729/10000000000) pt207.1 hd41.1 (by norm_num)) (imul_nx (-18880589/2500000000) (18880589/2500000000) pt207.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-8604955449/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-212834327/250000000) := sin_encl2 _ (4269/1024) (iadd (-8604955449/10000000000) (-212834327/250000000) (imul_py (-1069916357/1250000000) (-8558997673/10000000000) pt207.2 hd41.1 (by norm_num)) (imul_nx (-45624593/10000000000) (45624593/10000000000) pt207.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-819348853/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-98033383/1250000000) := imul_px (-819348853/10000000000) (-98033383/1250000000) hp41 hc41 (by norm_num)
  have hi41 : (-671934661/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-655208199/5000000000) := imul_px (-671934661/5000000000) (-655208199/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-50323669721/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-48873771529/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1164980763/1000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (13143374431/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp209 rp210 h1 h2
  have hx42 : (4390763/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4409493/1048576) := imul_nn (4390763/1048576) (4409493/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (4297/1024) (9365/1048576) (by norm_num) hx42
  have hc42 : (-5012596819/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4857042391/10000000000) := cos_encl2 _ (4297/1024) (isub (-5012596819/10000000000) (-4857042391/10000000000) (imul_py (-986983603/2000000000) (-986944239/2000000000) pt208.1 hd42.1 (by norm_num)) (imul_nx (-19419701/2500000000) (19419701/2500000000) pt208.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-546348689/625000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-540817691/625000000) := sin_encl2 _ (4297/1024) (iadd (-546348689/625000000) (-540817691/625000000) (imul_py (-8697504481/10000000000) (-8697157599/10000000000) pt208.2 hd42.1 (by norm_num)) (imul_nx (-44074543/10000000000) (44074543/10000000000) pt208.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-773461189/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-147718889/2000000000) := imul_px (-773461189/10000000000) (-147718889/2000000000) hp42 hc42 (by norm_num)
  have hi42 : (-674428081/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1315845851/10000000000) := imul_px (-674428081/5000000000) (-1315845851/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-5109713091/1000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-24806182987/5000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (2575237867/2500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (591376429/500000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp212 rp213 h1 h2
  have hx43 : (4418405/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4437147/1048576) := imul_nn (4418405/1048576) (4437147/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (1081/256) (9371/1048576) (by norm_num) hx43
  have hc43 : (-597845599/1250000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-36998787/80000000) := cos_encl2 _ (1081/256) (isub (-597845599/1250000000) (-36998787/80000000) (imul_py (-4703900507/10000000000) (-235185633/500000000) pt211.1 hd43.1 (by norm_num)) (imul_nx (-15772857/2000000000) (15772857/2000000000) pt211.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-1773324863/2000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1756439101/2000000000) := sin_encl2 _ (1081/256) (iadd (-1773324863/2000000000) (-1756439101/2000000000) (imul_py (-8824586111/10000000000) (-8824233709/10000000000) pt211.2 hd43.1 (by norm_num)) (imul_nx (-10509551/2500000000) (10509551/2500000000) pt211.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-729365519/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-21718617/312500000) := imul_px (-729365519/10000000000) (-21718617/312500000) hp43 hc43 (by norm_num)
  have hi43 : (-676074439/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1319738077/10000000000) := imul_px (-676074439/5000000000) (-1319738077/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-51826496429/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-25153680859/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (894880259/1000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (10507790503/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp215 rp216 h1 h2
  have hx44 : (4445411/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4464413/1048576) := imul_nn (4445411/1048576) (4464413/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8701/2048) (9501/1048576) (by norm_num) hx44
  have hc44 : (-227750737/500000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4392762213/10000000000) := cos_encl2 _ (8701/2048) (isub (-227750737/500000000) (-4392762213/10000000000) (imul_py (-894796061/2000000000) (-559224581/1250000000) pt214.1 hd44.1 (by norm_num)) (imul_nx (-16206887/2000000000) (16206887/2000000000) pt214.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4491943803/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2225611067/2500000000) := sin_encl2 _ (8701/2048) (iadd (-4491943803/5000000000) (-2225611067/2500000000) (imul_py (-4471674749/5000000000) (-1117872797/1250000000) pt214.2 hd44.1 (by norm_num)) (imul_nx (-10134527/2500000000) (10134527/2500000000) pt214.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-137338999/2000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-652515911/10000000000) := imul_px (-137338999/2000000000) (-652515911/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1354373367/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-264479899/2000000000) := imul_px (-1354373367/10000000000) (-264479899/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-102564827/19531250) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-50959877629/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (7594429223/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (287043469/312500000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (3160109599/1250000000) (102564827/39062500) hM hS44 (by norm_num)
  have e2 := imul_nn (2127033497/2500000000) (2583391221/2500000000) hT hI44 (by norm_num)
  have e3 := icmul (-1510728989/500000000) (-7177675021/2500000000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (3574431/10000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (246233141/312500000) := iadd (3574431/10000000) (246233141/312500000) (iadd (1689450539/500000000) (9147540149/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-923083443/156250000) (-28545493953/5000000000) hT hS44 (by norm_num)
  have f2 := imul_py (-287043469/625000000) (-470943609/1250000000) hM hI44 (by norm_num)
  have f3 := icmul (-14898107037/2500000000) (-2909278889/500000000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (28757863/100000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (3547067873/5000000000) := isub (28757863/100000000) (3547067873/5000000000) (isub (-1382744787/250000000) (-26249146201/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3574431/10000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (28757863/100000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (1/2) (129/256) (9/8) (2529263/16777216) (3574431/10000000) (28757863/100000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨29, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp120 rp121 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt168.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt168.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt168.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt168.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (199970979/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1006092077/2000000000) := imul_nn (199970979/400000000) (1006092077/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4928753653/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (991999889/2000000000) := imul_nn (4928753653/10000000000) (991999889/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (599970979/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3006092077/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4928753653/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (991999889/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp122 rp123 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt169.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt169.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt169.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt169.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1880779519/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (958597213/5000000000) := imul_nn (1880779519/10000000000) (958597213/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1079292631/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5429627097/10000000000) := imul_nn (1079292631/2000000000) (5429627097/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8440026997/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16947654811/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1290652101/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5194813271/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (6933453/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4493727/500000000) := imul_nn (6933453/1250000000) (4493727/500000000) hp4 hc4 (by norm_num)
  have hi4 : (309083191/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2486357513/5000000000) := imul_nn (309083191/625000000) (2486357513/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8467760809/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17037529351/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1908818483/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (240036587/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp126 rp127 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt171.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-263904189/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-507415563/5000000000) := imul_px (-263904189/2500000000) (-507415563/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (67029113/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2162607973/5000000000) := imul_nn (67029113/156250000) (2162607973/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7939952431/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (640907929/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2445051387/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9843778757/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp128 rp129 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt172.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt172.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt172.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt172.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1746236261/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1702082349/10000000000) := imul_px (-1746236261/10000000000) (-1702082349/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3633129353/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1836935833/5000000000) := imul_nn (3633129353/10000000000) (1836935833/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14133668601/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3580153969/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23193540449/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1168071459/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-271808851/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-426021631/2000000000) := imul_px (-271808851/1250000000) (-426021631/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3033315899/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1538141289/5000000000) := imul_nn (3033315899/10000000000) (1538141289/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11959197793/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12190507721/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6556714087/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13218855879/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt174.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt174.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt174.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt174.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2437742269/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-478673387/2000000000) := imul_px (-2437742269/10000000000) (-478673387/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1250369881/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (79529267/312500000) := imul_nn (1250369881/5000000000) (79529267/312500000) hp8 hs8 (by norm_num)
  have hS8 : (2380363881/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4898570393/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2872759611/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14491324151/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp134 rp135 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt175.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt175.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt175.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt175.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2591315529/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-318470497/1250000000) := imul_px (-2591315529/10000000000) (-318470497/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1016817417/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (64941637/312500000) := imul_nn (1016817417/5000000000) (64941637/312500000) hp9 hs9 (by norm_num)
  have hS9 : (1386027999/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (724937681/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (961288467/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15530390343/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt176.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt176.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt176.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt176.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-533975747/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-65701313/250000000) := imul_px (-533975747/2000000000) (-65701313/250000000) hp10 hc10 (by norm_num)
  have hi10 : (813274099/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (417565001/2500000000) := imul_nn (813274099/5000000000) (417565001/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (213013063/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (462132429/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16193889571/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3273104069/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp138 rp139 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2697482931/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1328762311/5000000000) := imul_px (-2697482931/10000000000) (-1328762311/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (127101207/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (656934187/5000000000) := imul_nn (127101207/1000000000) (656934187/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1562778329/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (490949917/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8414697803/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4255613633/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp140 rp141 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt178.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt178.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt178.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt178.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1344710063/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1325867123/5000000000) := imul_px (-1344710063/5000000000) (-1325867123/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (19207483/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1001801643/10000000000) := imul_nn (19207483/200000000) (1001801643/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1126641797/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-343967289/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17309582681/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35046710707/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt179.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt179.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt179.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt179.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2656400557/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2621164347/10000000000) := imul_px (-2656400557/10000000000) (-2621164347/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (172104071/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (728110137/10000000000) := imul_nn (172104071/2500000000) (728110137/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1891521177/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-132363957/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17653790823/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8943705211/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt180.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt180.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt180.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt180.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-651513083/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-64334659/250000000) := imul_px (-651513083/2500000000) (-64334659/250000000) hp14 hc14 (by norm_num)
  have hi14 : (44907171/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (486647859/10000000000) := imul_nn (44907171/1000000000) (486647859/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3194547343/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1176497057/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8939163339/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36261468703/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt181.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt181.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2543346879/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2513186691/10000000000) := imul_px (-2543346879/10000000000) (-2513186691/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (239881281/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (68893253/2500000000) := imul_nn (239881281/10000000000) (68893253/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-1786488313/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1049458997/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35996534637/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7307408343/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16 : (1628525/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1635475/524288) := imul_nn (1628525/524288) (1635475/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6375/2048) (3475/524288) (by norm_num) hx16
  have hc16 : (-1249720221/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9993725023/10000000000) := cos_encl2 _ (6375/2048) (isub (-1249720221/1250000000) (-9993725023/10000000000) (imul_py (-4997926589/5000000000) (-9995633613/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-190859/1000000000) (190859/1000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (27712229/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (354209919/10000000000) := sin_encl2 _ (6375/2048) (iadd (27712229/1250000000) (354209919/10000000000) (imul_nn (35993839/1250000000) (287957039/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_nx (-828161/125000000) (828161/125000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2472518283/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2444893409/10000000000) := imul_px (-2472518283/10000000000) (-2444893409/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (5423679/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (87598657/10000000000) := imul_nn (5423679/1000000000) (87598657/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1425619981/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2168113077/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (36050771427/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9156160093/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp150 rp151 h1 h2
  have hx17 : (3328141/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3342195/1048576) := imul_nn (3328141/1048576) (3342195/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3257/1024) (7027/1048576) (by norm_num) hx17
  have hc17 : (-9994985789/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1248690753/1250000000) := cos_encl2 _ (3257/1024) (isub (-9994985789/10000000000) (-1248690753/1250000000) (imul_py (-312261503/312500000) (-9992143717/10000000000) pt183.1 hd17.1 (by norm_num)) (imul_nx (-2617693/10000000000) (2617693/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-228789119/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-64728473/2000000000) := sin_encl2 _ (3257/1024) (iadd (-228789119/5000000000) (-64728473/2000000000) (imul_py (-12206709/312500000) (-78121183/2000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-1339271/200000000) (1339271/200000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2397461019/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2369775989/10000000000) := imul_px (-2397461019/10000000000) (-2369775989/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-54878817/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-38388203/5000000000) := imul_px (-54878817/5000000000) (-38388203/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13802420867/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6605170687/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (35941013793/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (18273931983/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp152 rp153 h1 h2
  have hx18 : (1697707/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1705045/524288) := imul_nn (1697707/524288) (1705045/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3323/1024) (3669/524288) (by norm_num) hx18
  have hc18 : (-398147719/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1242373233/1250000000) := cos_encl2 _ (3323/1024) (isub (-398147719/400000000) (-1242373233/1250000000) (imul_py (-9946461197/10000000000) (-4973108821/5000000000) pt184.1 hd18.1 (by norm_num)) (imul_nx (-3615889/5000000000) (3615889/5000000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1103003107/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-963765893/10000000000) := sin_encl2 _ (3323/1024) (iadd (-1103003107/10000000000) (-963765893/10000000000) (imul_py (-1033397153/10000000000) (-1033371847/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-34802977/5000000000) (34802977/5000000000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1159884869/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-229033359/1000000000) := imul_px (-1159884869/5000000000) (-229033359/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-2570617/100000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-69403/3125000) := imul_px (-2570617/100000000) (-69403/3125000) hp18 hs18 (by norm_num)
  have hS18 : (-3224438121/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3875168741/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (35683952093/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (18162887183/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp154 rp155 h1 h2
  have hx19 : (3458929/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3473551/1048576) := imul_nn (3458929/1048576) (3473551/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3385/1024) (7311/1048576) (by norm_num) hx19
  have hc19 : (-197541857/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9854076413/10000000000) := cos_encl2 _ (3385/1024) (isub (-197541857/200000000) (-9854076413/10000000000) (imul_py (-9865704533/10000000000) (-986546473/1000000000) pt185.1 hd19.1 (by norm_num)) (imul_nx (-11388317/10000000000) (11388317/10000000000) pt185.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1702149591/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-195567041/1250000000) := sin_encl2 _ (3385/1024) (iadd (-1702149591/10000000000) (-195567041/1250000000) (imul_py (-1633362811/10000000000) (-408330777/2500000000) pt185.2 hd19.1 (by norm_num)) (imul_nx (-3439339/500000000) (3439339/500000000) pt185.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-560012239/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1104634381/5000000000) := imul_px (-560012239/2500000000) (-1104634381/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-193017241/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-87691659/2500000000) := imul_px (-193017241/5000000000) (-87691659/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-18362239561/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8854971863/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (35297917611/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3597500773/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp156 rp157 h1 h2
  have hx20 : (219949/65536) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (220883/65536) := imul_nn (219949/65536) (220883/65536) hT hL20 (by norm_num)
  have hd20 := dtrig _ (861/256) (467/65536) (by norm_num) hx20
  have hc20 : (-1954188739/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4869679879/5000000000) := cos_encl2 _ (861/256) (isub (-1954188739/2000000000) (-4869679879/5000000000) (imul_py (-1951055113/2000000000) (-609689243/625000000) pt186.1 hd20.1 (by norm_num)) (imul_nx (-1566813/1000000000) (1566813/1000000000) pt186.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2268286757/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2129201581/10000000000) := sin_encl2 _ (861/256) (iadd (-2268286757/10000000000) (-2129201581/10000000000) (imul_py (-1099386041/5000000000) (-68709883/312500000) pt186.2 hd20.1 (by norm_num)) (imul_nx (-2780587/400000000) (2780587/400000000) pt186.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2159432873/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1063704119/5000000000) := imul_px (-2159432873/10000000000) (-1063704119/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-501303983/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-465090221/10000000000) := imul_px (-501303983/10000000000) (-465090221/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10260836217/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-4959337991/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8699153407/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (35509917509/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp158 rp159 h1 h2
  have hx21 : (894125/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (897875/262144) := imul_nn (894125/262144) (897875/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (875/256) (1875/262144) (by norm_num) hx21
  have hc21 : (-4820011689/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-600046423/625000000) := cos_encl2 _ (875/256) (isub (-4820011689/5000000000) (-600046423/625000000) (imul_py (-4810253059/5000000000) (-2405065007/2500000000) pt187.1 hd21.1 (by norm_num)) (imul_nx (-975863/500000000) (975863/500000000) pt187.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-559504383/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-265982967/1000000000) := sin_encl2 _ (875/256) (iadd (-559504383/2000000000) (-265982967/1000000000) (imul_py (-2728710693/10000000000) (-682160223/2500000000) pt187.2 hd21.1 (by norm_num)) (imul_nx (-34405611/5000000000) (34405611/5000000000) pt187.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-415751497/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1022904283/5000000000) := imul_px (-415751497/2000000000) (-1022904283/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-75406581/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-283389653/5000000000) := imul_px (-75406581/1250000000) (-283389653/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22600429919/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2188316053/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1709668049/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (34943138203/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp160 rp161 h1 h2
  have hx22 : (907787/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (911605/262144) := imul_nn (907787/262144) (911605/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7107/2048) (1909/262144) (by norm_num) hx22
  have hc22 : (-4744190927/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9441125479/10000000000) := cos_encl2 _ (7107/2048) (isub (-4744190927/5000000000) (-9441125479/10000000000) (imul_py (-9464879151/10000000000) (-4732314091/5000000000) pt188.1 hd22.1 (by norm_num)) (imul_nx (-23502703/10000000000) (23502703/10000000000) pt188.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-412039779/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1579190643/5000000000) := sin_encl2 _ (7107/2048) (iadd (-412039779/1250000000) (-1579190643/5000000000) (imul_py (-806848137/2500000000) (-322730697/1000000000) pt188.2 hd22.1 (by norm_num)) (imul_nx (-17231421/2500000000) (17231421/2500000000) pt188.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-999326337/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-982413919/5000000000) := imul_px (-999326337/5000000000) (-982413919/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-694343393/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-65730251/1000000000) := imul_px (-694343393/10000000000) (-65730251/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24599082593/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1490499273/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (33499017587/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (34285835693/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp162 rp163 h1 h2
  have hx23 : (920809/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (924695/262144) := imul_nn (920809/262144) (924695/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7209/2048) (1943/262144) (by norm_num) hx23
  have hc23 : (-4659927023/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4632415247/5000000000) := cos_encl2 _ (7209/2048) (isub (-4659927023/5000000000) (-4632415247/5000000000) (imul_py (-1161558737/1250000000) (-2323053661/2500000000) pt189.1 hd23.1 (by norm_num)) (imul_nx (-547683/200000000) (547683/200000000) pt189.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1881733233/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3625614207/10000000000) := sin_encl2 _ (7209/2048) (iadd (-1881733233/5000000000) (-3625614207/10000000000) (imul_py (-92364777/250000000) (-3694489593/10000000000) pt189.2 hd23.1 (by norm_num)) (imul_nx (-34437693/5000000000) (34437693/5000000000) pt189.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1919668567/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-188510173/1000000000) := imul_px (-1919668567/10000000000) (-188510173/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-387592351/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-368849253/5000000000) := imul_px (-387592351/5000000000) (-368849253/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-662968779/250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12866545049/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6544766577/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (33548137187/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp164 rp165 h1 h2
  have hx24 : (933341/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (937251/262144) := imul_nn (933341/262144) (937251/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7307/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-570996577/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2268504697/2500000000) := cos_encl2 _ (7307/2048) (isub (-570996577/625000000) (-2268504697/2500000000) (imul_py (-2276277153/2500000000) (-569053463/625000000) pt190.1 hd24.1 (by norm_num)) (imul_nx (-1541831/500000000) (1541831/500000000) pt190.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4202755001/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-254177067/625000000) := sin_encl2 _ (7307/2048) (iadd (-4202755001/10000000000) (-254177067/625000000) (imul_py (-413485153/1000000000) (-4134736543/10000000000) pt190.2 hd24.1 (by norm_num)) (imul_nx (-67903471/10000000000) (67903471/10000000000) pt190.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1798692/9765625) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1806803341/10000000000) := imul_px (-1798692/9765625) (-1806803341/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-52956267/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-809780953/10000000000) := imul_px (-52956267/625000000) (-809780953/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-3545076471/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27539893439/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (31876532613/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (16369178117/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp166 rp167 h1 h2
  have hx25 : (3781319/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3797305/1048576) := imul_nn (3781319/1048576) (3797305/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7401/2048) (7993/1048576) (by norm_num) hx25
  have hc25 : (-1117559137/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8870874133/10000000000) := cos_encl2 _ (7401/2048) (isub (-1117559137/1250000000) (-8870874133/10000000000) (imul_py (-1781160597/2000000000) (-2226386061/2500000000) pt191.1 hd25.1 (by norm_num)) (imul_nx (-34670111/10000000000) (34670111/10000000000) pt191.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-4616146891/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-896048377/2000000000) := sin_encl2 _ (7401/2048) (iadd (-4616146891/10000000000) (-896048377/2000000000) (imul_py (-4548260459/10000000000) (-4548128317/10000000000) pt191.2 hd25.1 (by norm_num)) (imul_nx (-2121451/312500000) (2121451/312500000) pt191.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1765753477/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-865056923/5000000000) := imul_px (-1765753477/10000000000) (-865056923/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-182338839/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-54612209/625000000) := imul_px (-182338839/2000000000) (-54612209/625000000) hp25 hs25 (by norm_num)
  have hS25 : (-6025273049/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-5854001457/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (15482419209/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3186456089/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp217 rp218 h1 h2
  have hx26 : (239211/65536) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (240213/65536) := imul_nn (239211/65536) (240213/65536) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7491/2048) (501/65536) (by norm_num) hx26
  have hc26 : (-4367560893/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1731882641/2000000000) := cos_encl2 _ (7491/2048) (isub (-4367560893/5000000000) (-1731882641/2000000000) (imul_py (-8697394567/10000000000) (-1087142553/1250000000) pt192.1 hd26.1 (by norm_num)) (imul_nx (-37727219/10000000000) (37727219/10000000000) pt192.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-2500800147/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4868478953/10000000000) := sin_encl2 _ (7491/2048) (iadd (-2500800147/5000000000) (-4868478953/10000000000) (imul_py (-4935111727/10000000000) (-30843547/62500000) pt192.2 hd26.1 (by norm_num)) (imul_nx (-66488567/10000000000) (66488567/10000000000) pt192.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-338287017/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1655567957/10000000000) := imul_px (-338287017/2000000000) (-1655567957/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-121061309/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-930790293/10000000000) := imul_px (-121061309/1250000000) (-930790293/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-3181780033/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15462787621/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (14998173973/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (30933770597/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp219 rp220 h1 h2
  have hx27 : (3871727/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3888145/1048576) := imul_nn (3871727/1048576) (3888145/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3789/1024) (8209/1048576) (by norm_num) hx27
  have hc27 : (-2130364409/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-8438213139/10000000000) := cos_encl2 _ (3789/1024) (isub (-2130364409/2500000000) (-8438213139/10000000000) (imul_py (-211999133/250000000) (-1695941091/2000000000) pt193.1 hd27.1 (by norm_num)) (imul_nx (-10373079/2500000000) (10373079/2500000000) pt193.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1073280993/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2616734063/5000000000) := sin_encl2 _ (3789/1024) (iadd (-1073280993/2000000000) (-2616734063/5000000000) (imul_py (-2650008877/5000000000) (-5299855337/10000000000) pt193.2 hd27.1 (by norm_num)) (imul_nx (-66387211/10000000000) (66387211/10000000000) pt193.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-323795679/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-791326667/5000000000) := imul_px (-323795679/2000000000) (-791326667/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-509777439/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-490789083/5000000000) := imul_px (-509777439/5000000000) (-490789083/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-1337471149/400000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1015882143/312500000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (7244198267/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (29952192431/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp221 rp222 h1 h2
  have hx28 : (3914035/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3930829/1048576) := imul_nn (3914035/1048576) (3930829/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7661/2048) (8397/1048576) (by norm_num) hx28
  have hc28 : (-830342447/1000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1642568307/2000000000) := cos_encl2 _ (7661/2048) (isub (-830342447/1000000000) (-1642568307/2000000000) (imul_py (-41291327/50000000) (-1651600121/2000000000) pt194.1 hd28.1 (by norm_num)) (imul_nx (-4515907/1000000000) (4515907/1000000000) pt194.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-2852687209/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2786464583/5000000000) := sin_encl2 _ (7661/2048) (iadd (-2852687209/5000000000) (-2786464583/5000000000) (imul_py (-5639242201/10000000000) (-5639061383/10000000000) pt194.2 hd28.1 (by norm_num)) (imul_nx (-66132217/10000000000) (66132217/10000000000) pt194.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-387226999/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1512196351/10000000000) := imul_px (-387226999/2500000000) (-1512196351/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-532135873/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1026120267/10000000000) := imul_px (-532135873/5000000000) (-1026120267/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34985686721/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34020424927/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (13956260661/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (7231518041/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp223 rp224 h1 h2
  have hx29 : (30903/8192) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (31033/8192) := imul_nn (30903/8192) (31033/8192) hT hL29 (by norm_num)
  have hd29 := dtrig _ (3871/1024) (65/8192) (by norm_num) hx29
  have hc29 : (-8076129789/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-62353713/78125000) := cos_encl2 _ (3871/1024) (isub (-8076129789/10000000000) (-62353713/78125000) (imul_py (-250900903/312500000) (-8028576157/10000000000) pt195.1 hd29.1 (by norm_num)) (imul_nx (-47300893/10000000000) (47300893/10000000000) pt195.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-11767721/19531250) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2948737439/5000000000) := sin_encl2 _ (3871/1024) (iadd (-11767721/19531250) (-2948737439/5000000000) (imul_py (-1490341961/2500000000) (-2980590093/5000000000) pt195.2 hd29.1 (by norm_num)) (imul_nx (-15926327/2500000000) (15926327/2500000000) pt195.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-740051971/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-57744147/400000000) := imul_px (-740051971/5000000000) (-57744147/400000000) hp29 hc29 (by norm_num)
  have hi29 : (-1104208917/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1066698757/10000000000) := imul_px (-1104208917/10000000000) (-1066698757/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36465790663/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17732014301/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (5361662481/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (27859373407/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (17454951577/10000000000) (18090450837/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (30033687491/10000000000) (31341795083/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-21461507159/5000000000) (-1674580263/400000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (18262499/40000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (1513547869/2000000000) := iadd (18262499/40000000) (1513547869/2000000000) (iadd (11872159767/2500000000) (308951537/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1282000453/312500000) (-39730794543/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-13820861027/10000000000) (-13194716261/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (-32022058593/10000000000) (-30934263953/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (1552482859/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (6112125077/10000000000) := isub (1552482859/5000000000) (6112125077/10000000000) (isub (-5565859647/2000000000) (-6477483379/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (18262499/40000000)^2 ≤ PRe 29 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1552482859/5000000000)^2 ≤ PIm 29 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 29 σ t (129/256) (65/128) (9/8) (3074743/16777216) (18262499/40000000) (1552482859/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp225 rp226 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1250819603/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2516492741/5000000000) := imul_nn (1250819603/2500000000) (2516492741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4899000721/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4928767149/10000000000) := imul_nn (4899000721/10000000000) (4928767149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3750819603/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7516492741/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4899000721/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4928767149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp227 rp228 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1900797283/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1938759489/10000000000) := imul_nn (1900797283/10000000000) (1938759489/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (214510981/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2698244181/5000000000) := imul_nn (214510981/400000000) (2698244181/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3380815139/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16971744971/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5130887623/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10325255511/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp229 rp230 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (21783189/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (120033503/10000000000) := imul_nn (21783189/2500000000) (120033503/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2458988807/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2472696261/5000000000) := imul_nn (2458988807/5000000000) (2472696261/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16991208451/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8545889237/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (758987643/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15270648033/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp231 rp232 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-254184199/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-195594691/2000000000) := imul_px (-254184199/2500000000) (-195594691/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4270690249/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1076309323/2500000000) := imul_nn (4270690249/10000000000) (1076309323/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3194894331/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16113805019/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19450443109/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (783035413/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp233 rp234 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-851051761/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-165826029/1000000000) := imul_px (-851051761/5000000000) (-165826029/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (724552687/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (915771853/2500000000) := imul_nn (724552687/2000000000) (915771853/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (14272368133/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14455544729/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1442075409/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23238972737/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp235 rp236 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2130247231/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-417060907/2000000000) := imul_px (-2130247231/10000000000) (-417060907/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3029756493/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (768236787/2500000000) := imul_nn (3029756493/10000000000) (768236787/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (6071060451/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6185120097/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26102963037/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5262383977/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp237 rp238 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-478706057/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1174697091/5000000000) := imul_px (-478706057/2000000000) (-1174697091/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (156485597/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (636910837/2500000000) := imul_nn (156485597/625000000) (636910837/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (9748590617/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2505211503/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28606732589/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28859563233/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp239 rp240 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2548277003/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-62620433/250000000) := imul_px (-2548277003/10000000000) (-62620433/250000000) hp9 hc9 (by norm_num)
  have hi9 : (1021075763/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2086504683/10000000000) := imul_nn (1021075763/5000000000) (2086504683/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3600156807/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1879007173/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6129776823/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7736516979/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp241 rp242 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-657065941/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2586831543/10000000000) := imul_px (-657065941/2500000000) (-2586831543/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (65607529/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (168330953/1000000000) := imul_nn (65607529/400000000) (168330953/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (91440997/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4929197149/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1614453617/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16314688723/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp243 rp244 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-33223483/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2618114281/10000000000) := imul_px (-33223483/125000000) (-2618114281/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (128883883/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (665678343/5000000000) := imul_nn (128883883/1000000000) (665678343/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (191417121/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (577770717/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3357791117/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8490183533/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp245 rp246 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-331509349/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2614353799/10000000000) := imul_px (-331509349/1250000000) (-2614353799/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (981755981/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1023317959/10000000000) := imul_nn (981755981/10000000000) (1023317959/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-368951791/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-303270931/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34559667151/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34984052091/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp247 rp248 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-327707041/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-646626487/2500000000) := imul_px (-327707041/1250000000) (-646626487/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (712066669/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (375734357/5000000000) := imul_nn (712066669/10000000000) (375734357/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-335955991/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2889776879/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1763586691/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7147104161/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp249 rp250 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2573442009/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-317588777/1250000000) := imul_px (-2573442009/10000000000) (-317588777/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (238352303/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (514422587/10000000000) := imul_nn (238352303/5000000000) (514422587/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5933001919/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1086097419/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17874219213/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1132810731/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp251 rp252 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2513336257/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2483115757/10000000000) := imul_px (-2513336257/10000000000) (-2483115757/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (268946697/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (152279613/5000000000) := imul_nn (268946697/10000000000) (152279613/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-65987017/78125000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1978400713/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36017385123/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18277251309/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp253 rp254 h1 h2
  have hx16 : (3243301/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3257051/1048576) := imul_nn (3243301/1048576) (3257051/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1587/512) (6875/1048576) (by norm_num) hx16
  have hc16 : (-4996970073/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1997644347/2000000000) := cos_encl2 _ (1587/512) (isub (-4996970073/5000000000) (-1997644347/2000000000) (imul_py (-2497797079/2500000000) (-1998194713/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-275183/1000000000) (275183/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (177096553/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (485216801/10000000000) := sin_encl2 _ (1587/512) (iadd (177096553/5000000000) (485216801/10000000000) (imul_nn (209850221/5000000000) (83941893/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8188417/1250000000) (8188417/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-305618627/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1208612553/5000000000) := imul_px (-305618627/1250000000) (-1208612553/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (85717407/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (14838121/1250000000) := imul_nn (85717407/10000000000) (14838121/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-1361410899/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5165413979/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3610310253/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18336603793/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp255 rp256 h1 h2
  have hx17 : (1657171/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1664173/524288) := imul_nn (1657171/524288) (1664173/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6487/2048) (3501/524288) (by norm_num) hx17
  have hc17 : (-156224653/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4997348957/5000000000) := cos_encl2 _ (6487/2048) (isub (-156224653/156250000) (-4997348957/5000000000) (imul_py (-9996649293/10000000000) (-9996426413/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-1728499/10000000000) (1728499/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-162801569/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-192089563/10000000000) := sin_encl2 _ (6487/2048) (iadd (-162801569/5000000000) (-192089563/10000000000) (imul_py (-258849237/10000000000) (-32355433/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-66753901/10000000000) (66753901/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-59296971/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-93796277/400000000) := imul_px (-59296971/250000000) (-93796277/400000000) hp17 hc17 (by norm_num)
  have hi17 : (-1544833/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-45067109/10000000000) := imul_px (-1544833/200000000) (-45067109/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-828947877/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-12675734883/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (450323261/125000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (36628140477/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp257 rp258 h1 h2
  have hx18 : (3381207/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3395625/1048576) := imul_nn (3381207/1048576) (3395625/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3309/1024) (7209/1048576) (by norm_num) hx18
  have hc18 : (-9965828747/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1244156897/1250000000) := cos_encl2 _ (3309/1024) (isub (-9965828747/10000000000) (-1244156897/1250000000) (imul_py (-9959659651/10000000000) (-622464017/625000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-771137/1250000000) (771137/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-241447769/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-414411893/5000000000) := sin_encl2 _ (3309/1024) (iadd (-241447769/2500000000) (-414411893/5000000000) (imul_py (-179463607/2000000000) (-897296827/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68473041/10000000000) (68473041/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1148261109/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-113393567/500000000) := imul_px (-1148261109/5000000000) (-113393567/500000000) hp18 hc18 (by norm_num)
  have hi18 : (-222556571/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-2950771/156250000) := imul_px (-222556571/10000000000) (-2950771/156250000) hp18 hs18 (by norm_num)
  have hS18 : (-62238753/40000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14943606223/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (35803304309/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (36439291133/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp259 rp260 h1 h2
  have hx19 : (430557/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (432419/131072) := imul_nn (430557/131072) (432419/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3371/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-1979551107/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9876220921/10000000000) := cos_encl2 _ (3371/1024) (isub (-1979551107/2000000000) (-9876220921/10000000000) (imul_py (-1977422587/2000000000) (-9886863521/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-53213/50000000) (53213/50000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1568559513/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-357016513/2500000000) := sin_encl2 _ (3371/1024) (iadd (-1568559513/10000000000) (-357016513/2500000000) (imul_py (-749165841/5000000000) (-1498293883/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-70227831/10000000000) (70227831/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-277383063/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-437782389/2000000000) := imul_px (-277383063/1250000000) (-437782389/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-43958637/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-98909/3125000) := imul_px (-43958637/1250000000) (-98909/3125000) hp19 hs19 (by norm_num)
  have hS19 : (-8889376377/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2141564771/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (35451635213/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (36122782333/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (4182743693/5000000000) (17090781/19531250) hM hS19 (by norm_num)
  have e2 := imul_nn (19775365267/5000000000) (40468804583/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-5270278197/1250000000) (-8317865391/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (719249043/1250000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3051983/4000000) := iadd (719249043/1250000000) (3051983/4000000) (iadd (149738181/31250000) (9843856891/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3983551789/2000000000) (-19113465581/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1777918193/1000000000) (-4327592189/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-835214103/1250000000) (-1879271/3125000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (3406277011/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5347429173/10000000000) := isub (3406277011/10000000000) (5347429173/10000000000) (isub (-2607390189/10000000000) (-1334283651/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (719249043/1250000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3406277011/10000000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (65/128) (131/256) (717/640) (3761431/16777216) (719249043/1250000000) (3406277011/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4989749887/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5019376751/10000000000) := imul_nn (4989749887/10000000000) (5019376751/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1221438539/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (983088043/2000000000) := imul_nn (1221438539/2500000000) (983088043/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14989749887/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15019376751/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1221438539/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (983088043/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp263 rp264 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1892657531/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (965228599/5000000000) := imul_nn (1892657531/10000000000) (965228599/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1067961921/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5373379143/10000000000) := imul_nn (1067961921/2000000000) (5373379143/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8441203709/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16949833949/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10225563761/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5144409679/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp265 rp266 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5416387/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (29846311/2500000000) := imul_nn (5416387/625000000) (29846311/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (244570893/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4918684151/10000000000) := imul_nn (244570893/500000000) (4918684151/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1696906961/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17069219193/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15116981621/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15207503509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp267 rp268 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-50518237/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-121480541/1250000000) := imul_px (-50518237/500000000) (-121480541/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (265245319/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2139127831/5000000000) := imul_nn (265245319/625000000) (2139127831/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1595870487/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3219474973/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (774436269/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19485759171/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp269 rp270 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1690232003/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-823347331/5000000000) := imul_px (-1690232003/10000000000) (-823347331/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3597496271/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3637538781/10000000000) := imul_nn (3597496271/10000000000) (3637538781/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14268472867/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14450680203/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5739600749/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (722603061/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp271 rp272 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2114116007/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1034756959/5000000000) := imul_px (-2114116007/10000000000) (-1034756959/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (751703543/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3049677361/10000000000) := imul_nn (751703543/2500000000) (3049677361/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (607717843/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2476233257/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1622826073/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26172975313/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp273 rp274 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2374166919/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2330387877/10000000000) := imul_px (-2374166919/10000000000) (-2330387877/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2483514369/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1263516613/5000000000) := imul_nn (2483514369/10000000000) (1263516613/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9780189941/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1256347301/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28448731537/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28700008539/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp275 rp276 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-315812389/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2483410593/10000000000) := imul_px (-315812389/1250000000) (-2483410593/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (506174711/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (517168289/2500000000) := imul_nn (506174711/2500000000) (517168289/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (7253690829/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1513473563/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30473430381/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6153736339/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp277 rp278 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2604730211/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-640917141/2500000000) := imul_px (-2604730211/10000000000) (-640917141/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1625501669/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (834118563/5000000000) := imul_nn (1625501669/10000000000) (834118563/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2324480309/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5003699251/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (641978641/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32436918821/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp279 rp280 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-82284357/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-162106593/625000000) := imul_px (-82284357/312500000) (-162106593/625000000) hp11 hc11 (by norm_num)
  have hi11 : (127682293/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1318944541/10000000000) := imul_nn (127682293/1000000000) (1318944541/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1007930597/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2409993763/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1668787749/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16877931681/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp281 rp282 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2626456589/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2589099817/10000000000) := imul_px (-2626456589/10000000000) (-2589099817/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (121534059/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1013433031/10000000000) := imul_nn (121534059/1250000000) (1013433031/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-122119079/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-89553027/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8587006863/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34769296393/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp283 rp284 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-162219997/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2560720373/10000000000) := imul_px (-162219997/625000000) (-2560720373/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (176241971/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (743977011/10000000000) := imul_nn (176241971/2500000000) (743977011/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3206115347/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2739826427/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4381624417/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8878318351/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp285 rp286 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-127352453/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2514653511/10000000000) := imul_px (-127352453/500000000) (-2514653511/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (471815677/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (509146723/10000000000) := imul_nn (471815677/10000000000) (509146723/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5753164407/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2627239969/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35524811013/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (36022420127/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp287 rp288 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1243444771/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-491397449/2000000000) := imul_px (-1243444771/5000000000) (-491397449/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (266116713/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (60270897/2000000000) := imul_nn (266116713/10000000000) (60270897/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8240053949/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7711467183/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17895463863/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9080943653/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp289 rp290 h1 h2
  have hx16 : (3243301/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3257051/1048576) := imul_nn (3243301/1048576) (3257051/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1587/512) (6875/1048576) (by norm_num) hx16
  have hc16 : (-4996970073/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1997644347/2000000000) := cos_encl2 _ (1587/512) (isub (-4996970073/5000000000) (-1997644347/2000000000) (imul_py (-2497797079/2500000000) (-1998194713/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-275183/1000000000) (275183/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (177096553/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (485216801/10000000000) := sin_encl2 _ (1587/512) (iadd (177096553/5000000000) (485216801/10000000000) (imul_nn (209850221/5000000000) (83941893/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8188417/1250000000) (8188417/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-151163249/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2391187123/10000000000) := imul_px (-151163249/625000000) (-2391187123/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (10599259/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (29356569/2500000000) := imul_nn (10599259/1250000000) (29356569/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-10658665933/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5051327153/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17937860899/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4555150111/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4893473179/10000000000) (2602213363/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (4002385213/1000000000) (4082553287/1000000000) hT hI16 (by norm_num)
  have e3 := icmul (-151163249/39062500) (-2391187123/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1243906713/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1942741407/2500000000) := iadd (1243906713/2000000000) (1942741407/2500000000) (iadd (44917325309/10000000000) (11507489899/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11941036679/10000000000) (-1127077371/1000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-8896777561/5000000000) (-3475460549/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (10599259/78125000) (29356569/156250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (71148913/200000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (258303813/500000000) := isub (71148913/200000000) (258303813/500000000) (isub (2718133033/5000000000) (1630695353/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1243906713/2000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (71148913/200000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (131/256) (33/64) (717/640) (2030109/8388608) (1243906713/2000000000) (71148913/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp225 rp226 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt168.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt168.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt168.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt168.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (498575689/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (501685827/1000000000) := imul_nn (498575689/1000000000) (501685827/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4915426749/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1236646963/2500000000) := imul_nn (4915426749/10000000000) (1236646963/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1498575689/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1501685827/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4915426749/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1236646963/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp227 rp228 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt169.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt169.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt169.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt169.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1872725509/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1908984653/10000000000) := imul_nn (1872725509/10000000000) (1908984653/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (335834627/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1081275291/2000000000) := imul_nn (335834627/625000000) (1081275291/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16858482399/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16925842923/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10288780781/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10352964307/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp229 rp230 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (27584031/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (89389173/10000000000) := imul_nn (27584031/5000000000) (89389173/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4918623001/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (618232487/1250000000) := imul_nn (4918623001/10000000000) (618232487/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16913650461/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (531726003/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7603701891/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15298824203/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp231 rp232 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt171.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-16390643/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-31514719/312500000) := imul_px (-16390643/156250000) (-31514719/312500000) hp5 hc5 (by norm_num)
  have hi5 : (266436121/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4298109597/10000000000) := imul_nn (266436121/625000000) (4298109597/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15864649309/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (125052821/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9735190859/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (97984669/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp233 rp234 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt172.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt172.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt172.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt172.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1734056897/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-211276371/1250000000) := imul_px (-1734056897/10000000000) (-211276371/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3607789649/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (729649549/2000000000) := imul_nn (3607789649/10000000000) (729649549/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3532648103/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (357913753/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23078171367/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4649036309/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp235 rp236 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2158004999/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-528494493/2500000000) := imul_px (-2158004999/10000000000) (-528494493/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3010346201/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1526493977/5000000000) := imul_nn (3010346201/10000000000) (1526493977/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11972587413/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3050643037/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (407633087/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26298169499/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp237 rp238 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt174.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt174.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt174.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt174.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-151126303/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1187002437/5000000000) := imul_px (-151126303/625000000) (-1187002437/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2480509067/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1262173959/5000000000) := imul_nn (2480509067/10000000000) (1262173959/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1910913313/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4914283637/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5713805327/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28822517417/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp239 rp240 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt175.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt175.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt175.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt175.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1284584903/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-50519809/200000000) := imul_px (-1284584903/5000000000) (-50519809/200000000) hp9 hc9 (by norm_num)
  have hi9 : (2016255123/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2060372391/10000000000) := imul_nn (2016255123/10000000000) (2060372391/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6985396759/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (912822103/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15292640879/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1930180613/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp241 rp242 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt176.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt176.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt176.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt176.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-330746479/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2604520837/10000000000) := imul_px (-330746479/1250000000) (-2604520837/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1611984023/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (165530399/1000000000) := imul_nn (1611984023/10000000000) (165530399/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (4339424927/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4698055987/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32197265781/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16269096899/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp243 rp244 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-106893349/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2632748681/10000000000) := imul_px (-106893349/400000000) (-2632748681/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1259162501/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1301618901/10000000000) := imul_nn (1259162501/10000000000) (1301618901/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (833545601/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1032653653/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16728214141/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33839812699/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp245 rp246 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt178.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt178.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt178.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt178.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-83232529/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-525223861/2000000000) := imul_px (-83232529/312500000) (-525223861/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (95109723/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (496062231/5000000000) := imul_nn (95109723/1000000000) (496062231/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-498174863/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-560811999/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4300940689/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34831937161/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp247 rp248 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt179.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt179.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt179.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt179.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1314959147/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2595032847/10000000000) := imul_px (-1314959147/5000000000) (-2595032847/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (68155317/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (720851441/10000000000) := imul_nn (68155317/1000000000) (720851441/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-181313401/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1577922423/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17544539341/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17776394301/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp249 rp250 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt180.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt180.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt180.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt180.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-161207801/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2546993951/10000000000) := imul_px (-161207801/625000000) (-2546993951/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (444466073/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (120414207/2500000000) := imul_nn (444466073/10000000000) (120414207/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1551398209/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5702838797/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7106708951/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3603444543/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp251 rp252 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt181.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt181.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1258292069/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2486741519/10000000000) := imul_px (-1258292069/5000000000) (-2486741519/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (47471423/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (54534651/2000000000) := imul_nn (47471423/2000000000) (54534651/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4361088487/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2047395079/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3577090187/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7261423737/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp253 rp254 h1 h2
  have hx16 : (1628525/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1635475/524288) := imul_nn (1628525/524288) (1635475/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6375/2048) (3475/524288) (by norm_num) hx16
  have hc16 : (-1249720221/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9993725023/10000000000) := cos_encl2 _ (6375/2048) (isub (-1249720221/1250000000) (-9993725023/10000000000) (imul_py (-4997926589/5000000000) (-9995633613/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-190859/1000000000) (190859/1000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (27712229/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (354209919/10000000000) := sin_encl2 _ (6375/2048) (iadd (27712229/1250000000) (354209919/10000000000) (imul_nn (35993839/1250000000) (287957039/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_nx (-828161/125000000) (828161/125000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-48917679/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2418556943/10000000000) := imul_px (-48917679/200000000) (-2418556943/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (53652549/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (86655031/10000000000) := imul_nn (53652549/10000000000) (86655031/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2792015231/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10608137259/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35824554419/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9098443429/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp255 rp256 h1 h2
  have hx17 : (3328141/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3342195/1048576) := imul_nn (3328141/1048576) (3342195/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3257/1024) (7027/1048576) (by norm_num) hx17
  have hc17 : (-9994985789/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1248690753/1250000000) := cos_encl2 _ (3257/1024) (isub (-9994985789/10000000000) (-1248690753/1250000000) (imul_py (-312261503/312500000) (-9992143717/10000000000) pt183.1 hd17.1 (by norm_num)) (imul_nx (-2617693/10000000000) (2617693/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-228789119/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-64728473/2000000000) := sin_encl2 _ (3257/1024) (iadd (-228789119/5000000000) (-64728473/2000000000) (imul_py (-12206709/312500000) (-78121183/2000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-1339271/200000000) (1339271/200000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2371074167/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1171846761/5000000000) := imul_px (-2371074167/10000000000) (-1171846761/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-13568703/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-75931381/10000000000) := imul_px (-13568703/1250000000) (-75931381/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13539135091/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-12951830781/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7143200959/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7263568467/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp257 rp258 h1 h2
  have hx18 : (1697707/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1705045/524288) := imul_nn (1697707/524288) (1705045/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3323/1024) (3669/524288) (by norm_num) hx18
  have hc18 : (-398147719/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1242373233/1250000000) := cos_encl2 _ (3323/1024) (isub (-398147719/400000000) (-1242373233/1250000000) (imul_py (-9946461197/10000000000) (-4973108821/5000000000) pt184.1 hd18.1 (by norm_num)) (imul_nx (-3615889/5000000000) (3615889/5000000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1103003107/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-963765893/10000000000) := sin_encl2 _ (3323/1024) (iadd (-1103003107/10000000000) (-963765893/10000000000) (imul_py (-1033397153/10000000000) (-1033371847/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-34802977/5000000000) (34802977/5000000000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-458745131/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1132310023/5000000000) := imul_px (-458745131/2000000000) (-1132310023/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-50835133/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-219596203/10000000000) := imul_px (-50835133/2000000000) (-219596203/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-7916430373/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15216450827/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3546182913/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (9024561533/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp259 rp260 h1 h2
  have hx19 : (3458929/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3473551/1048576) := imul_nn (3458929/1048576) (3473551/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3385/1024) (7311/1048576) (by norm_num) hx19
  have hc19 : (-197541857/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9854076413/10000000000) := cos_encl2 _ (3385/1024) (isub (-197541857/200000000) (-9854076413/10000000000) (imul_py (-9865704533/10000000000) (-986546473/1000000000) pt185.1 hd19.1 (by norm_num)) (imul_nx (-11388317/10000000000) (11388317/10000000000) pt185.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1702149591/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-195567041/1250000000) := sin_encl2 _ (3385/1024) (iadd (-1702149591/10000000000) (-195567041/1250000000) (imul_py (-1633362811/10000000000) (-408330777/2500000000) pt185.2 hd19.1 (by norm_num)) (imul_nx (-3439339/500000000) (3439339/500000000) pt185.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-553607989/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-546000989/2500000000) := imul_px (-553607989/2500000000) (-546000989/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-190809913/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-346755331/10000000000) := imul_px (-190809913/5000000000) (-346755331/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9023646351/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17400454783/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4385026163/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (35751490801/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp291 rp292 h1 h2
  have hx20 : (219949/65536) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (220883/65536) := imul_nn (219949/65536) (220883/65536) hT hL20 (by norm_num)
  have hd20 := dtrig _ (861/256) (467/65536) (by norm_num) hx20
  have hc20 : (-1954188739/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4869679879/5000000000) := cos_encl2 _ (861/256) (isub (-1954188739/2000000000) (-4869679879/5000000000) (imul_py (-1951055113/2000000000) (-609689243/625000000) pt186.1 hd20.1 (by norm_num)) (imul_nx (-1566813/1000000000) (1566813/1000000000) pt186.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2268286757/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2129201581/10000000000) := sin_encl2 _ (861/256) (iadd (-2268286757/10000000000) (-2129201581/10000000000) (imul_py (-1099386041/5000000000) (-68709883/312500000) pt186.2 hd20.1 (by norm_num)) (imul_nx (-2780587/400000000) (2780587/400000000) pt186.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-26678877/125000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-525664537/2500000000) := imul_px (-26678877/125000000) (-525664537/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-247735921/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-2298397/50000000) := imul_px (-247735921/5000000000) (-2298397/50000000) hp20 hs20 (by norm_num)
  have hS20 : (-10090801431/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19503112931/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (17292368731/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (35291811401/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp293 rp294 h1 h2
  have hx21 : (894125/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (897875/262144) := imul_nn (894125/262144) (897875/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (875/256) (1875/262144) (by norm_num) hx21
  have hc21 : (-4820011689/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-600046423/625000000) := cos_encl2 _ (875/256) (isub (-4820011689/5000000000) (-600046423/625000000) (imul_py (-4810253059/5000000000) (-2405065007/2500000000) pt187.1 hd21.1 (by norm_num)) (imul_nx (-975863/500000000) (975863/500000000) pt187.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-559504383/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-265982967/1000000000) := sin_encl2 _ (875/256) (iadd (-559504383/2000000000) (-265982967/1000000000) (imul_py (-2728710693/10000000000) (-682160223/2500000000) pt187.2 hd21.1 (by norm_num)) (imul_nx (-34405611/5000000000) (34405611/5000000000) pt187.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2054181689/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1579393/7812500) := imul_px (-2054181689/10000000000) (-1579393/7812500) hp21 hc21 (by norm_num)
  have hi21 : (-37257549/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-560078847/10000000000) := imul_px (-37257549/625000000) (-560078847/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22235784551/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21524735971/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (16994308339/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (17365866277/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (2102024997/2000000000) (10944175209/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (19038936061/5000000000) (9768299781/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (-43137815469/10000000000) (-33167253/7812500) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (2725090819/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (7563290493/10000000000) := iadd (2725090819/5000000000) (7563290493/10000000000) (iadd (48587997107/10000000000) (50017374333/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1250762881/500000000) (-24114430767/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-17094524617/10000000000) (-16596004237/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-782408529/625000000) (-11761655787/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (835600601/2500000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (2749315157/5000000000) := isub (835600601/2500000000) (2749315157/5000000000) (isub (-8419253383/10000000000) (-140398123/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2725090819/5000000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (835600601/2500000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (65/128) (131/256) (9/8) (1787519/8388608) (2725090819/5000000000) (835600601/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt168.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt168.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt168.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt168.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4972275743/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1000658629/2000000000) := imul_nn (4972275743/10000000000) (1000658629/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (490213577/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1233303183/2500000000) := imul_nn (490213577/1000000000) (1233303183/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14972275743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3000658629/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (490213577/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1233303183/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp263 rp264 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt169.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt169.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt169.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt169.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (116544123/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (950404933/5000000000) := imul_nn (116544123/625000000) (950404933/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (41799561/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1345806223/2500000000) := imul_nn (41799561/78125000) (1345806223/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16836981711/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16904103011/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5126239789/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1289554703/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp265 rp266 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (438961/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (88906413/10000000000) := imul_nn (438961/80000000) (88906413/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2446029881/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4919149001/10000000000) := imul_nn (2446029881/5000000000) (4919149001/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4222962959/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1062063089/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (757226967/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (121884693/80000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp267 rp268 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt171.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-104242689/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-250537687/2500000000) := imul_px (-104242689/1000000000) (-250537687/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (33890089/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2135586319/5000000000) := imul_nn (33890089/80000000) (2135586319/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7924712473/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3997714669/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3876160093/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19506759263/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp269 rp270 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt172.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt172.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt172.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt172.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-344392503/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-839211249/5000000000) := imul_px (-344392503/2000000000) (-839211249/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3582626921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (724560523/2000000000) := imul_nn (3582626921/10000000000) (724560523/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14127462431/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7156218089/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11481713693/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11564780939/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp271 rp272 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2141663581/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2097970229/10000000000) := imul_px (-2141663581/10000000000) (-2097970229/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2987550861/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (757467327/2500000000) := imul_nn (2987550861/10000000000) (757467327/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (239715977/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12214465949/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25950978247/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13079715593/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp273 rp274 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt174.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt174.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt174.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt174.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2398459357/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2354799471/10000000000) := imul_px (-2398459357/10000000000) (-2354799471/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2460442059/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1251963127/5000000000) := imul_nn (2460442059/10000000000) (1251963127/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9587339493/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4929833239/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14205710153/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5598312/1953125) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp275 rp276 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt175.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt175.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt175.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt175.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2547213363/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2504402773/10000000000) := imul_px (-2547213363/10000000000) (-2504402773/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1999023757/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1021382097/5000000000) := imul_nn (1999023757/10000000000) (1021382097/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (704012613/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1471052741/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30410444063/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15353060817/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp277 rp278 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt176.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt176.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt176.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt176.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2622279721/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-322649933/1250000000) := imul_px (-2622279721/10000000000) (-322649933/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1597550013/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (410120587/2500000000) := imul_nn (1597550013/10000000000) (410120587/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (4417846409/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4774064241/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8001998519/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16173301991/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp279 rp280 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt177.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-529483949/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2608203451/10000000000) := imul_px (-529483949/2000000000) (-2608203451/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (49896931/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1289483999/10000000000) := imul_nn (49896931/400000000) (1289483999/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (221303333/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (216586079/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33255417351/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33636087981/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp281 rp282 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt178.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt178.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt178.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt178.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2637712931/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-260075167/1000000000) := imul_px (-2637712931/10000000000) (-260075167/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (235477469/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (491270427/5000000000) := imul_nn (235477469/2500000000) (491270427/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-867286267/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-679517/15625000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34197327227/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6923725767/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp283 rp284 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt179.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt179.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt179.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt179.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2603699551/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-513832453/2000000000) := imul_px (-2603699551/10000000000) (-513832453/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (337379291/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (28546599/400000000) := imul_nn (337379291/5000000000) (28546599/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-1735492909/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-600810629/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34872085809/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3533229381/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp285 rp286 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt180.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt180.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt180.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt180.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1276435767/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1260436401/5000000000) := imul_px (-1276435767/5000000000) (-1260436401/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (109976943/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (238358503/5000000000) := imul_nn (109976943/2500000000) (238358503/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-752982169/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5524925947/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35311993581/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (279757897/78125000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp287 rp288 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt181.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt181.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2490103247/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-492114971/2000000000) := imul_px (-2490103247/10000000000) (-492114971/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (234859531/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (67451009/2500000000) := imul_nn (234859531/10000000000) (67451009/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-8513960599/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3992750401/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (4443356639/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9019703713/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp289 rp290 h1 h2
  have hx16 : (1628525/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1635475/524288) := imul_nn (1628525/524288) (1635475/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6375/2048) (3475/524288) (by norm_num) hx16
  have hc16 : (-1249720221/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9993725023/10000000000) := cos_encl2 _ (6375/2048) (isub (-1249720221/1250000000) (-9993725023/10000000000) (imul_py (-4997926589/5000000000) (-9995633613/10000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-190859/1000000000) (190859/1000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (27712229/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (354209919/10000000000) := sin_encl2 _ (6375/2048) (iadd (27712229/1250000000) (354209919/10000000000) (imul_nn (35993839/1250000000) (287957039/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_nx (-828161/125000000) (828161/125000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2419536847/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1196252307/5000000000) := imul_px (-2419536847/10000000000) (-1196252307/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (13268653/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (42860791/5000000000) := imul_nn (13268653/2500000000) (42860791/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5466748723/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1297250677/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8899981931/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18082268217/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp295 rp296 h1 h2
  have hx17 : (3328141/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3342195/1048576) := imul_nn (3328141/1048576) (3342195/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3257/1024) (7027/1048576) (by norm_num) hx17
  have hc17 : (-9994985789/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1248690753/1250000000) := cos_encl2 _ (3257/1024) (isub (-9994985789/10000000000) (-1248690753/1250000000) (imul_py (-312261503/312500000) (-9992143717/10000000000) pt183.1 hd17.1 (by norm_num)) (imul_nx (-2617693/10000000000) (2617693/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-228789119/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-64728473/2000000000) := sin_encl2 _ (3257/1024) (iadd (-228789119/5000000000) (-64728473/2000000000) (imul_py (-12206709/312500000) (-78121183/2000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-1339271/200000000) (1339271/200000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-468995489/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-36217157/156250000) := imul_px (-468995489/2000000000) (-36217157/156250000) hp17 hc17 (by norm_num)
  have hi17 : (-21470979/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-15019131/2000000000) := imul_px (-21470979/2000000000) (-15019131/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13278474891/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1586987933/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (35492572829/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (36089440779/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (2402179/3906250) (3241815159/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (39762772997/10000000000) (40600620877/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-7972923313/2000000000) (-615691669/156250000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (377983417/625000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7679984379/10000000000) := iadd (377983417/625000000) (7679984379/10000000000) (iadd (45912351237/10000000000) (9416850239/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14938284253/10000000000) (-14223379349/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-2202724657/1250000000) (-4297928741/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (-365006643/2000000000) (-255325227/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1765028423/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2611725561/5000000000) := isub (1765028423/5000000000) (2611725561/5000000000) (isub (2253430711/10000000000) (3398417907/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (377983417/625000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1765028423/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (131/256) (33/64) (9/8) (3936193/16777216) (377983417/625000000) (1765028423/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (357/320) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (717/640) with g2 | g2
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
    rcases le_total t (717/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (357/320) ≤ |s.im| → |s.im| ≤ (9/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c51
end EM

#print axioms EM.RB_T120_c51.zeta_ne_zero_rect
