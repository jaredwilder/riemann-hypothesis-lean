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

namespace RB_T120_c53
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

theorem pt0 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((168048141/500000000) ≤ Real.cos (2515/2048) ∧ Real.cos (2515/2048) ≤ (3360962821/10000000000)) ∧ ((2354569081/2500000000) ≤ Real.sin (2515/2048) ∧ Real.sin (2515/2048) ≤ (376731053/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((13118811/625000000) ≤ Real.cos (1587/1024) ∧ Real.cos (1587/1024) ≤ (209900977/10000000000)) ∧ ((2499449209/2500000000) ≤ Real.sin (1587/1024) ∧ Real.sin (1587/1024) ≤ (9997796837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-283170407/1250000000) ≤ Real.cos (3685/2048) ∧ Real.cos (3685/2048) ≤ (-453072651/2000000000)) ∧ ((2435006793/2500000000) ≤ Real.sin (3685/2048) ∧ Real.sin (3685/2048) ≤ (9740027173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2094045021/5000000000) ≤ Real.cos (2051/1024) ∧ Real.cos (2051/1024) ≤ (-4188090041/10000000000)) ∧ ((9080743461/10000000000) ≤ Real.sin (2051/1024) ∧ Real.sin (2051/1024) ≤ (4540371731/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6844949593/10000000000) ≤ Real.cos (4761/2048) ∧ Real.cos (4761/2048) ≤ (-855618699/1250000000)) ∧ ((911271991/1250000000) ≤ Real.sin (4761/2048) ∧ Real.sin (4761/2048) ≤ (7290175929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7743876119/10000000000) ≤ Real.cos (5031/2048) ∧ Real.cos (5031/2048) ≤ (-3871938059/5000000000)) ∧ ((1581778719/2500000000) ≤ Real.sin (5031/2048) ∧ Real.sin (5031/2048) ≤ (6327114877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8956398651/10000000000) ≤ Real.cos (2745/1024) ∧ Real.cos (2745/1024) ≤ (-179127973/200000000)) ∧ ((2223899909/5000000000) ≤ Real.sin (2745/1024) ∧ Real.sin (2745/1024) ≤ (4447799819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9627187531/10000000000) ≤ Real.cos (5873/2048) ∧ Real.cos (5873/2048) ≤ (-962718753/1000000000)) ∧ ((541008697/2000000000) ≤ Real.sin (5873/2048) ∧ Real.sin (5873/2048) ≤ (1352521743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4908696881/5000000000) ≤ Real.cos (3021/1024) ∧ Real.cos (3021/1024) ≤ (-9817393761/10000000000)) ∧ ((38046181/200000000) ≤ Real.sin (3021/1024) ∧ Real.sin (3021/1024) ≤ (1902309051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-99348069/100000000) ≤ Real.cos (775/256) ∧ Real.cos (775/256) ≤ (-9934806899/10000000000)) ∧ ((142500651/1250000000) ≤ Real.sin (775/256) ∧ Real.sin (775/256) ≤ (1140005209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((1655164069/5000000000) ≤ Real.cos (1263/1024) ∧ Real.cos (1263/1024) ≤ (3310328139/10000000000)) ∧ ((9436192431/10000000000) ≤ Real.sin (1263/1024) ∧ Real.sin (1263/1024) ≤ (589762027/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((36608649/2500000000) ≤ Real.cos (3187/2048) ∧ Real.cos (3187/2048) ≤ (146434597/10000000000)) ∧ ((9998927787/10000000000) ≤ Real.sin (3187/2048) ∧ Real.sin (3187/2048) ≤ (2499731947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-1168319973/5000000000) ≤ Real.cos (925/512) ∧ Real.cos (925/512) ≤ (-467327989/2000000000)) ∧ ((4861587029/5000000000) ≤ Real.sin (925/512) ∧ Real.sin (925/512) ≤ (9723174059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-4267738477/10000000000) ≤ Real.cos (515/256) ∧ Real.cos (515/256) ≤ (-1066934619/2500000000)) ∧ ((9043583819/10000000000) ≤ Real.sin (515/256) ∧ Real.sin (515/256) ≤ (452179191/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-1728953799/2500000000) ≤ Real.cos (4781/2048) ∧ Real.cos (4781/2048) ≤ (-1383163039/2000000000)) ∧ ((45143651/62500000) ≤ Real.sin (4781/2048) ∧ Real.sin (4781/2048) ≤ (7222984161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-7808345523/10000000000) ≤ Real.cos (1263/512) ∧ Real.cos (1263/512) ≤ (-3904172761/5000000000)) ∧ ((3123689333/5000000000) ≤ Real.sin (1263/512) ∧ Real.sin (1263/512) ≤ (6247378667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-9005783677/10000000000) ≤ Real.cos (5513/2048) ∧ Real.cos (5513/2048) ≤ (-2251445919/2500000000)) ∧ ((2173468447/5000000000) ≤ Real.sin (5513/2048) ∧ Real.sin (5513/2048) ≤ (869387379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-293334563/312500000) ≤ Real.cos (5713/2048) ∧ Real.cos (5713/2048) ≤ (-1877341203/2000000000)) ∧ ((431018963/1250000000) ≤ Real.sin (5713/2048) ∧ Real.sin (5713/2048) ≤ (689630341/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1931645099/2000000000) ≤ Real.cos (5897/2048) ∧ Real.cos (5897/2048) ≤ (-4829112747/5000000000)) ∧ ((103681669/400000000) ≤ Real.sin (5897/2048) ∧ Real.sin (5897/2048) ≤ (1296020863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-9840752393/10000000000) ≤ Real.cos (1517/512) ∧ Real.cos (1517/512) ≤ (-1230094049/1250000000)) ∧ ((1777524219/10000000000) ≤ Real.sin (1517/512) ∧ Real.sin (1517/512) ≤ (88876211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-9948478643/10000000000) ≤ Real.cos (3113/1024) ∧ Real.cos (3113/1024) ≤ (-4974239321/5000000000)) ∧ ((1013791251/10000000000) ≤ Real.sin (3113/1024) ∧ Real.sin (3113/1024) ≤ (253447813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-2497797079/2500000000) ≤ Real.cos (1587/512) ∧ Real.cos (1587/512) ≤ (-1998237663/2000000000)) ∧ ((52463683/1250000000) ≤ Real.sin (1587/512) ∧ Real.sin (1587/512) ≤ (83941893/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-4997926589/5000000000) ≤ Real.cos (6375/2048) ∧ Real.cos (6375/2048) ≤ (-9995853177/10000000000)) ∧ ((143978519/5000000000) ≤ Real.sin (6375/2048) ∧ Real.sin (6375/2048) ≤ (287957039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-312261503/312500000) ≤ Real.cos (3257/1024) ∧ Real.cos (3257/1024) ≤ (-1998473619/2000000000)) ∧ ((-12206709/312500000) ≤ Real.sin (3257/1024) ∧ Real.sin (3257/1024) ≤ (-390614687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (155508047/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (156431397/312500000) := imul_nn (155508047/312500000) (156431397/312500000) hp2 hc2 (by norm_num)
  have hi2 : (4872542979/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (980429841/2000000000) := imul_nn (4872542979/10000000000) (980429841/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (468008047/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (468931397/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4872542979/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (980429841/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (376910513/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (961095219/5000000000) := imul_nn (376910513/2000000000) (961095219/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5316942829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5350368823/10000000000) := imul_nn (5316942829/10000000000) (5350368823/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16860810069/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8463997571/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (636842863/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2563129507/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (86194161/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (118740499/10000000000) := imul_nn (86194161/10000000000) (118740499/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (973000223/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2446060299/5000000000) := imul_nn (973000223/2000000000) (2446060299/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1694700423/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17046735641/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15054486923/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7572319313/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-125504077/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-241438397/2500000000) := imul_px (-125504077/1250000000) (-241438397/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4217327589/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2125721561/5000000000) := imul_nn (4217327589/10000000000) (2125721561/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7971485807/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16080982053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1204488407/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4849020437/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-335688679/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-408802409/2500000000) := imul_px (-335688679/2000000000) (-408802409/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (893101299/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (722433717/2000000000) := imul_nn (893101299/2500000000) (722433717/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14264528219/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14445772417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5711054927/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23008250333/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2098107233/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-410768547/2000000000) := imul_px (-2098107233/10000000000) (-410768547/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2984045379/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (756646053/2500000000) := imul_nn (2984045379/10000000000) (756646053/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (6083210493/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6195964841/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25828265087/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5206966909/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1177480111/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1155767491/5000000000) := imul_px (-1177480111/5000000000) (-1155767491/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1231711339/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2506589861/10000000000) := imul_nn (1231711339/5000000000) (2506589861/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2452865191/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (100803947/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5658337553/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14270712203/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-626226777/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2462186779/10000000000) := imul_px (-626226777/2500000000) (-2462186779/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (250924411/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (205099383/1000000000) := imul_nn (250924411/1250000000) (205099383/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (913319207/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7618207921/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30299083053/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7648104559/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2581406987/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-508142593/2000000000) := imul_px (-2581406987/10000000000) (-508142593/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1610946603/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1653299429/10000000000) := imul_nn (1610946603/10000000000) (1653299429/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4725146669/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1269373739/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3988753707/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6449143533/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-652137737/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1284761997/5000000000) := imul_px (-652137737/2500000000) (-1284761997/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1264918923/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1306647977/10000000000) := imul_nn (1264918923/10000000000) (1306647977/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2116595721/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1253985481/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33174948579/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16776182821/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2601085723/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-256408981/1000000000) := imul_px (-2601085723/10000000000) (-256408981/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (481440291/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (50182177/500000000) := imul_nn (481440291/5000000000) (50182177/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-242245001/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-876857/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34137829161/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17278004591/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2569644543/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-507038399/2000000000) := imul_px (-2569644543/10000000000) (-507038399/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (348969953/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (46035007/625000000) := imul_nn (348969953/5000000000) (46035007/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-610826909/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2591310843/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34835769067/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17646284647/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-157557961/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-311107913/1250000000) := imul_px (-157557961/625000000) (-311107913/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (466976751/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (100785017/2000000000) := imul_nn (466976751/10000000000) (100785017/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5575061921/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5080174147/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17651372909/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35796494379/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-307590169/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2431133283/10000000000) := imul_px (-307590169/1250000000) (-2431133283/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (131658233/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (59636699/2000000000) := imul_nn (131658233/5000000000) (59636699/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8035783273/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-751130743/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8891515571/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18047338937/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3608948491/10000000000) (3892332523/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (7935677647/2000000000) (20218659403/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-922770507/250000000) (-7293399849/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3188258223/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1965663021/2500000000) := iadd (3188258223/5000000000) (1965663021/2500000000) (iadd (21643668363/5000000000) (44329651329/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9002588449/10000000000) (-8379802351/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-4370839899/2500000000) (-1068023843/625000000) hM hI15 (by norm_num)
  have f3 := icmul (394974699/1000000000) (178910097/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1806520307/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1030762051/2000000000) := isub (1806520307/5000000000) (1030762051/2000000000) (isub (8085793039/10000000000) (1820711449/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3188258223/5000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1806520307/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (33/64) (133/256) (717/640) (2076195/8388608) (3188258223/5000000000) (1806520307/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4962802111/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4992268913/10000000000) := imul_nn (4962802111/10000000000) (4992268913/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2429684011/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4888893701/10000000000) := imul_nn (2429684011/5000000000) (4888893701/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14962802111/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14992268913/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2429684011/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4888893701/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1876482583/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (956979503/5000000000) := imul_nn (1876482583/10000000000) (956979503/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1323543689/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5327456841/10000000000) := imul_nn (1323543689/2500000000) (5327456841/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8419642347/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16906227919/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5076771389/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5108175271/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (10716083/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4723969/400000000) := imul_nn (10716083/1250000000) (4723969/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4838727379/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2432850037/5000000000) := imul_nn (4838727379/10000000000) (2432850037/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8462506679/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2128040893/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14992270157/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1885256327/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-19954803/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-479850551/5000000000) := imul_px (-19954803/200000000) (-479850551/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1047724281/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1056199627/2500000000) := imul_nn (1047724281/2500000000) (1056199627/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1990909151/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8032313021/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19183167281/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4826712281/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-104171059/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-162380447/1000000000) := imul_px (-104171059/625000000) (-162380447/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3547488591/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (896743799/2500000000) := imul_nn (3547488591/10000000000) (896743799/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1782567033/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3610205393/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (177583249/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (71543201/31250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2082219543/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1019144989/5000000000) := imul_px (-2082219543/10000000000) (-1019144989/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2961448647/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3003665731/10000000000) := imul_nn (2961448647/10000000000) (3003665731/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12178316721/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6201265797/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25692104519/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25897490051/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1167954277/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2292835093/10000000000) := imul_px (-1167954277/5000000000) (-2292835093/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (488698809/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1243155753/5000000000) := imul_nn (488698809/2000000000) (1243155753/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9842408167/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10109696501/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7033899641/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28383801557/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1241749799/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2441144497/10000000000) := imul_px (-1241749799/5000000000) (-2441144497/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (398047947/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (63545799/312500000) := imul_nn (398047947/2000000000) (63545799/312500000) hp9 hs9 (by norm_num)
  have hS9 : (7358908569/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1917138001/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30125838299/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (243338137/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2558292577/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-629490811/2500000000) := imul_px (-2558292577/10000000000) (-629490811/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (63860883/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1638495471/10000000000) := imul_nn (63860883/400000000) (1638495471/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (600076999/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (128764719/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15861180187/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8013940649/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-80757221/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2545568201/10000000000) := imul_px (-80757221/312500000) (-2545568201/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (50125041/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1294465919/10000000000) := imul_nn (50125041/400000000) (1294465919/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (55409623/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2605020559/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32975486399/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6670045703/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp62 rp63 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1287979981/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-507864311/2000000000) := imul_px (-1287979981/5000000000) (-507864311/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (238394869/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (62121789/625000000) := imul_nn (238394869/2500000000) (62121789/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-179787521/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (16424751/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (271432527/80000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34344177139/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2544027227/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-50198359/200000000) := imul_px (-2544027227/10000000000) (-50198359/200000000) hp13 hc13 (by norm_num)
  have hi13 : (345490973/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (729217193/10000000000) := imul_nn (345490973/5000000000) (729217193/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2903602269/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1222109473/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34620047821/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8768348583/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1164823091/10000000000) (1395090153/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (772459817/200000000) (4911645261/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-33072353951/10000000000) (-652578667/200000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (671545999/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8059318891/10000000000) := iadd (671545999/1000000000) (8059318891/10000000000) (iadd (39787813941/10000000000) (40688252241/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3252941917/10000000000) (-2726831761/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-16851669933/10000000000) (-16498616539/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (4491382649/5000000000) (9479823509/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3765851113/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2571036437/5000000000) := isub (3765851113/10000000000) (2571036437/5000000000) (isub (6622837311/5000000000) (3531209543/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (671545999/1000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3765851113/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (133/256) (67/128) (717/640) (553225/2097152) (671545999/1000000000) (3765851113/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4958830609/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4989764587/10000000000) := imul_nn (4958830609/10000000000) (4989764587/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4888880297/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4919873667/10000000000) := imul_nn (4888880297/10000000000) (4919873667/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14958830609/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14989764587/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4888880297/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4919873667/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1856720699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (118291879/625000000) := imul_nn (1856720699/10000000000) (118291879/625000000) hp3 hc3 (by norm_num)
  have hi3 : (66592899/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (536017241/1000000000) := imul_nn (66592899/125000000) (536017241/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4203887827/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16882434651/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10216312217/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10280046077/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (54573791/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8842627/1000000000) := imul_nn (54573791/10000000000) (8842627/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4865639551/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4892582937/10000000000) := imul_nn (4865639551/10000000000) (4892582937/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16870125099/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16970860921/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1885243971/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7586314507/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1035893827/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-124483759/1250000000) := imul_px (-1035893827/10000000000) (-124483759/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2104855821/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (530550561/1250000000) := imul_nn (2104855821/5000000000) (530550561/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1979278909/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15974990849/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1929166341/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9708516751/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1709952601/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1666716183/10000000000) := imul_px (-1709952601/10000000000) (-1666716183/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (711527911/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3597535197/10000000000) := imul_nn (711527911/2000000000) (3597535197/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14124278671/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7154137333/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4569860593/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23014568699/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2125446207/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-520520891/2500000000) := imul_px (-2125446207/10000000000) (-520520891/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2964927937/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3006926151/10000000000) := imul_nn (2964927937/10000000000) (3006926151/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (749927029/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6113095551/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12907115451/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (520429897/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2379056137/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1167874543/5000000000) := imul_px (-2379056137/10000000000) (-1167874543/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2440537023/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2483669821/10000000000) := imul_nn (2440537023/10000000000) (2483669821/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9619776327/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (309076313/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1130190717/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28505164671/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-252544433/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1241499777/5000000000) := imul_px (-252544433/1000000000) (-1241499777/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1981939627/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (506326573/2500000000) := imul_nn (1981939627/10000000000) (506326573/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (7094331997/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3703721231/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (944897111/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30530470963/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-519759871/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-255808689/1000000000) := imul_px (-519759871/2000000000) (-255808689/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (98952827/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1625793173/10000000000) := imul_nn (98952827/625000000) (1625793173/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2247766321/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1212338893/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1988747049/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4019533017/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2622737761/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-258388679/1000000000) := imul_px (-2622737761/10000000000) (-258388679/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (247158673/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (79841381/625000000) := imul_nn (247158673/2000000000) (79841381/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1872794881/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1132734391/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33055746149/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4179215779/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-653058333/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-257562911/1000000000) := imul_px (-653058333/2500000000) (-257562911/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (932811281/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (973049773/10000000000) := imul_nn (932811281/10000000000) (973049773/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-739438451/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-38770041/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3398855743/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6881355201/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt77.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1288871299/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-79485929/312500000) := imul_px (-1288871299/5000000000) (-79485929/312500000) hp13 hc13 (by norm_num)
  have hi13 : (83503971/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (88318783/1250000000) := imul_nn (83503971/1250000000) (88318783/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-3317181049/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-356713757/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17328294599/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35113326269/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt78.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt78.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-315836267/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2495018811/10000000000) := imul_px (-315836267/1250000000) (-2495018811/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (108849023/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (117956989/2500000000) := imul_nn (108849023/2500000000) (117956989/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1168774237/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5348728867/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3509198529/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1423406169/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt79.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt79.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt79.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt79.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2463901241/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1217341571/5000000000) := imul_px (-2463901241/10000000000) (-1217341571/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (7262131/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (133482517/5000000000) := imul_nn (7262131/312500000) (133482517/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4153886213/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7783412009/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17662186741/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35852119259/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1869843119/5000000000) (4024077269/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (19787168583/5000000000) (40333634167/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7391703723/2000000000) (-3652024713/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6355504789/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3918732153/5000000000) := iadd (6355504789/10000000000) (3918732153/5000000000) (iadd (10828505851/2500000000) (11089427859/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-467312199/500000000) (-4359926883/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-17365870267/10000000000) (-16972257571/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (21786393/62500000) (400447551/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3621538081/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5160193621/10000000000) := isub (3621538081/10000000000) (5160193621/10000000000) (isub (7626013591/10000000000) (8646016501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6355504789/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3621538081/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (33/64) (133/256) (9/8) (2076195/8388608) (6355504789/10000000000) (3621538081/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2472711169/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4976272169/10000000000) := imul_nn (2472711169/5000000000) (4976272169/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (975132233/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (981314047/2000000000) := imul_nn (975132233/2000000000) (981314047/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7472711169/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14976272169/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (975132233/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (981314047/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1848769899/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (235570631/1250000000) := imul_nn (1848769899/10000000000) (235570631/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (5304618931/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2668609223/5000000000) := imul_nn (5304618931/10000000000) (2668609223/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16794192237/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16860837217/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (318133753/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10243788681/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (27139531/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (87948713/10000000000) := imul_nn (27139531/5000000000) (87948713/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4839362367/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1216539979/2500000000) := imul_nn (4839362367/10000000000) (1216539979/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16848471299/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1694878593/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15019642463/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15109948597/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-12867521/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-989628843/10000000000) := imul_px (-12867521/125000000) (-989628843/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4183328907/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4217803987/10000000000) := imul_nn (4183328907/10000000000) (4217803987/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15819069619/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15959157087/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1920297137/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2415969073/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-849013193/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1655091267/10000000000) := imul_px (-849013193/5000000000) (-1655091267/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (706565187/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (357244387/1000000000) := imul_nn (706565187/2000000000) (357244387/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (14121043233/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (715203291/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4547159461/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11450098227/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-263668937/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2066316953/10000000000) := imul_px (-263668937/1250000000) (-2066316953/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (735618993/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2984156529/10000000000) := imul_nn (735618993/2500000000) (2984156529/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12011691737/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12237748867/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25678273277/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25884352983/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-589952383/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2316853309/10000000000) := imul_px (-589952383/2500000000) (-2316853309/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2420793531/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (246357689/1000000000) := imul_nn (2420793531/10000000000) (246357689/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (1930376441/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4960447779/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3512383351/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28347929873/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-500772261/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2461779403/10000000000) := imul_px (-500772261/2000000000) (-2461779403/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1965001623/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2007997561/10000000000) := imul_nn (1965001623/10000000000) (2007997561/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (71480209/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1491823231/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30064068431/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15177963717/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2575529211/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1267590801/5000000000) := imul_px (-2575529211/10000000000) (-1267590801/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (196133593/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1611235511/10000000000) := imul_nn (196133593/1250000000) (1611235511/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4572491689/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4923934553/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1265325487/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6393432589/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-129914281/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-639949273/2500000000) := imul_px (-129914281/500000000) (-639949273/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (612136003/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1265552143/10000000000) := imul_nn (612136003/5000000000) (1265552143/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1974206069/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2364137461/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32857409181/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2077044693/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp62 rp63 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-161687493/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2550749389/10000000000) := imul_px (-161687493/625000000) (-2550749389/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (461900317/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (60228149/625000000) := imul_nn (461900317/5000000000) (60228149/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-612793819/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-23326491/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6756241963/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1068636421/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt77.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-51040891/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2518192363/10000000000) := imul_px (-51040891/200000000) (-2518192363/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (66137197/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (699506519/10000000000) := imul_nn (66137197/1000000000) (699506519/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3164838369/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2704804291/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6888516357/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34895871991/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp80 rp81 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt78.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt78.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2500776513/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2469430221/10000000000) := imul_px (-2500776513/10000000000) (-2469430221/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (215465363/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (466988909/10000000000) := imul_nn (215465363/5000000000) (466988909/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2832807441/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-323389657/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34873512511/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (353628609/100000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1232923067/5000000000) (2722150901/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (2441826999/625000000) (39783218513/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17505435591/5000000000) (-17286011547/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (815525867/1250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (99166829/125000000) := iadd (815525867/1250000000) (99166829/125000000) (iadd (20767539059/5000000000) (21252684707/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6373816743/10000000000) (-5796759601/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8495374787/5000000000) (-8309704153/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (1508257541/2500000000) (3268922363/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3707746837/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5160959809/10000000000) := isub (3707746837/10000000000) (5160959809/10000000000) (isub (10245591563/10000000000) (11193989973/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (815525867/1250000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3707746837/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (133/256) (67/128) (9/8) (4258639/16777216) (815525867/1250000000) (3707746837/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4936000173/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4978770233/10000000000) := imul_nn (4936000173/10000000000) (4978770233/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4833124687/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2437837269/5000000000) := imul_nn (4833124687/10000000000) (2437837269/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14936000173/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14978770233/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4833124687/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2437837269/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (930222893/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (952881553/5000000000) := imul_nn (930222893/5000000000) (952881553/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (209957187/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5304643757/10000000000) := imul_nn (209957187/400000000) (5304643757/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16796445959/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16884533339/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5041027181/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2036063659/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp86 rp87 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (42402599/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (7341339/625000000) := imul_nn (42402599/5000000000) (7341339/625000000) hp4 hc4 (by norm_num)
  have hi4 : (1196651191/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (241971129/500000000) := imul_nn (1196651191/2500000000) (241971129/500000000) hp4 hs4 (by norm_num)
  have hS4 : (16881251157/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17001994763/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7434329563/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (120157927/80000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-198297441/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-236927391/2500000000) := imul_px (-198297441/2000000000) (-236927391/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (827706309/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (104958031/250000000) := imul_nn (827706309/2000000000) (104958031/250000000) hp5 hs5 (by norm_num)
  have hS5 : (993110247/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16054285199/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19007190671/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3843612423/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-413777973/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-160123273/1000000000) := imul_px (-413777973/2500000000) (-160123273/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (218636039/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3561956987/10000000000) := imul_nn (218636039/625000000) (3561956987/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (711732603/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14453052469/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4501073459/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11390009551/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp92 rp93 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-413290383/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-401507477/2000000000) := imul_px (-413290383/2000000000) (-401507477/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1458383973/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1490460221/5000000000) := imul_nn (1458383973/5000000000) (1490460221/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2433640029/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3111378771/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25422135241/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3220117443/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2317011503/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-225588743/1000000000) := imul_px (-2317011503/10000000000) (-225588743/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2404118603/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (616549431/2500000000) := imul_nn (2404118603/10000000000) (616549431/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4925594321/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5094813827/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6956563461/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7056784317/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp96 rp97 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1231137597/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2399597643/10000000000) := imul_px (-1231137597/5000000000) (-2399597643/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (244545877/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (201608723/1000000000) := imul_nn (244545877/1250000000) (201608723/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (923614181/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7790030011/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1489131043/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15121612249/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp98 rp99 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-253538547/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1236536209/5000000000) := imul_px (-253538547/1000000000) (-1236536209/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1568058913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1623824283/10000000000) := imul_nn (1568058913/10000000000) (1623824283/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2426763989/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5316957593/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31350679773/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31867048781/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-256013819/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-39036323/156250000) := imul_px (-256013819/1000000000) (-39036323/156250000) hp11 hc11 (by norm_num)
  have hi11 : (1229869097/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (256479513/2000000000) := imul_nn (1229869097/10000000000) (256479513/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (573347447/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2818632921/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3258054887/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16574723173/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2551077073/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2490500301/10000000000) := imul_px (-2551077073/10000000000) (-2490500301/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (46762293/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (984347421/10000000000) := imul_nn (46762293/500000000) (984347421/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-51537457/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (16406631/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3351579473/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34133793767/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-251866513/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2460123121/10000000000) := imul_px (-251866513/1000000000) (-2460123121/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (677273399/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (721947429/10000000000) := imul_nn (677273399/10000000000) (721947429/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-555270483/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2131990501/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34193068129/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8713935299/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp106 rp107 h1 h2
  have hx14 : (771705/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (775047/262144) := imul_nn (771705/262144) (775047/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3021/1024) (1671/262144) (by norm_num) hx14
  have hc14 : (-2457379941/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4902534153/5000000000) := cos_encl2 _ (3021/1024) (isub (-2457379941/2500000000) (-4902534153/5000000000) (imul_py (-4908696881/5000000000) (-2454298577/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-6063001/5000000000) (6063001/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (229961351/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392977729/2000000000) := sin_encl2 _ (3021/1024) (iadd (229961351/1250000000) (392977729/2000000000) (imul_nn (951135201/5000000000) (1902309051/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-31289797/5000000000) (31289797/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-123474187/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-75408421/312500000) := imul_px (-123474187/500000000) (-75408421/312500000) hp14 hc14 (by norm_num)
  have hi14 : (226377909/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (493641671/10000000000) := imul_nn (226377909/5000000000) (493641671/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1049167231/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4545059973/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34645823947/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35349382867/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp108 rp109 h1 h2
  have hx15 : (791891/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (795309/262144) := imul_nn (791891/262144) (795309/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (775/256) (1709/262144) (by norm_num) hx15
  have hc15 : (-9942238957/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927163719/10000000000) := cos_encl2 _ (775/256) (isub (-9942238957/10000000000) (-9927163719/10000000000) (imul_py (-99348069/100000000) (-155228059/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7432057/10000000000) (7432057/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (53760641/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1204773371/10000000000) := sin_encl2 _ (775/256) (iadd (53760641/500000000) (1204773371/10000000000) (imul_nn (569990491/5000000000) (1140005209/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32384081/5000000000) (32384081/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-150575469/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-73599771/312500000) := imul_px (-150575469/625000000) (-73599771/312500000) hp15 hc15 (by norm_num)
  have hi15 : (10203653/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (72985297/2500000000) := imul_nn (10203653/400000000) (72985297/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-7655043659/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1380050529/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (4362614409/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7128264811/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp111 rp112 h1 h2
  have hx16 : (3243301/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3257051/1048576) := imul_nn (3243301/1048576) (3257051/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1587/512) (6875/1048576) (by norm_num) hx16
  have hc16 : (-4996970073/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1997644347/2000000000) := cos_encl2 _ (1587/512) (isub (-4996970073/5000000000) (-1997644347/2000000000) (imul_py (-2497797079/2500000000) (-1998194713/2000000000) pt110.1 hd16.1 (by norm_num)) (imul_px (-275183/1000000000) (275183/1000000000) pt110.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (177096553/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (485216801/10000000000) := sin_encl2 _ (1587/512) (iadd (177096553/5000000000) (485216801/10000000000) (imul_nn (209850221/5000000000) (83941893/2000000000) pt110.2 hd16.1 (by norm_num)) (imul_nx (-8188417/1250000000) (8188417/1250000000) pt110.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2341291443/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-457961661/2000000000) := imul_px (-2341291443/10000000000) (-457961661/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (8119907/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (113672279/10000000000) := imul_nn (8119907/1000000000) (113672279/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4998167551/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-183801219/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17491057171/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17877498167/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (430784107/1000000000) (297742403/625000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1219591291/312500000) (40056769331/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2341291443/625000000) (-457961661/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2937049647/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8183714899/10000000000) := iadd (2937049647/5000000000) (8183714899/10000000000) (iadd (21667381191/5000000000) (44820647779/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11199019169/10000000000) (-10252661747/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-17039490441/10000000000) (-16397866097/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (8119907/62500000) (113672279/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (105627827/312500000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (2743821787/5000000000) := isub (105627827/312500000) (2743821787/5000000000) (isub (324927933/625000000) (3393414347/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2937049647/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (105627827/312500000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (67/128) (17/32) (717/640) (3930417/16777216) (2937049647/5000000000) (105627827/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (245935713/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4962816743/10000000000) := imul_nn (245935713/500000000) (4962816743/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4849329837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4893303277/10000000000) := imul_nn (4849329837/10000000000) (4893303277/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (745935713/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14962816743/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4849329837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4893303277/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (91648497/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (938247509/5000000000) := imul_nn (91648497/500000000) (938247509/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (328705287/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5314363561/10000000000) := imul_nn (328705287/625000000) (5314363561/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (83758421/50000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16839311761/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10108614429/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5103833419/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp86 rp87 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (5369437/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (87473741/10000000000) := imul_nn (5369437/1000000000) (87473741/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4787232911/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2419939969/5000000000) := imul_nn (4787232911/10000000000) (2419939969/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1680537857/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8463392751/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (744792367/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1880943347/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1022950309/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-195452671/2000000000) := imul_px (-1022950309/10000000000) (-195452671/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2065528947/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (838274111/2000000000) := imul_nn (2065528947/5000000000) (838274111/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15782428261/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15949522147/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9513452617/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19238917331/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-843091549/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-102005289/625000000) := imul_px (-843091549/5000000000) (-102005289/625000000) hp6 hc6 (by norm_num)
  have hi6 : (870929447/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3547527013/10000000000) := imul_nn (870929447/2500000000) (3547527013/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14096245163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14317437523/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11255311511/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2848305543/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp92 rp93 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2093378411/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-15899543/78125000) := imul_px (-2093378411/10000000000) (-15899543/78125000) hp7 hc7 (by norm_num)
  have hi7 : (36226019/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1480779487/5000000000) := imul_nn (36226019/125000000) (1480779487/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (187544793/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12282296019/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12704352271/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12874001659/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2340719127/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2279518607/10000000000) := imul_px (-2340719127/10000000000) (-2279518607/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (476356779/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2443647027/10000000000) := imul_nn (476356779/2000000000) (2443647027/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (77297181/80000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2500694353/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27790488437/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5638330069/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp96 rp97 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1241231443/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1209940677/5000000000) := imul_px (-1241231443/5000000000) (-1209940677/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (965779221/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1990836877/10000000000) := imul_nn (965779221/5000000000) (1990836877/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7179684739/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3791448029/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29722046879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15091243611/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp98 rp99 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-510493553/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2489983803/10000000000) := imul_px (-510493553/2000000000) (-2489983803/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (770547513/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (159680841/1000000000) := imul_nn (770547513/5000000000) (159680841/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2313608487/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1018582451/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6252628381/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1986205977/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1287030853/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2512289487/10000000000) := imul_px (-1287030853/5000000000) (-2512289487/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1201550583/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1253753353/10000000000) := imul_nn (1201550583/10000000000) (1253753353/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (513288817/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (161288923/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4058086561/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6606609797/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2562010357/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1250854211/5000000000) := imul_px (-2562010357/10000000000) (-1250854211/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (906039549/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (238585463/2500000000) := imul_nn (906039549/10000000000) (238585463/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-508855089/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (39457173/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33370732037/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33987390837/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt77.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1263301263/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-77132293/312500000) := imul_px (-1263301263/5000000000) (-77132293/312500000) hp13 hc13 (by norm_num)
  have hi13 : (324125431/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (692532949/10000000000) := imul_nn (324125431/5000000000) (692532949/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-607091523/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-238931903/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34018982899/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17339961893/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp106 rp107 h1 h2
  have hx14 : (3100187/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113445/1048576) := imul_nn (3100187/1048576) (3113445/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1517/512) (6629/1048576) (by norm_num) hx14
  have hc14 : (-1231498717/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4914659199/5000000000) := cos_encl2 _ (1517/512) (isub (-1231498717/1250000000) (-4914659199/5000000000) (imul_py (-9840752393/10000000000) (-9840555741/10000000000) pt78.1 hd14.1 (by norm_num)) (imul_px (-11237343/10000000000) (11237343/10000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (214409547/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (919868271/5000000000) := sin_encl2 _ (1517/512) (iadd (214409547/1250000000) (919868271/5000000000) (imul_nn (888744349/5000000000) (88876211/500000000) pt78.2 hd14.1 (by norm_num)) (imul_nx (-31106161/5000000000) (31106161/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1237564451/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-604759381/2500000000) := imul_px (-1237564451/5000000000) (-604759381/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (422136891/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (462199537/10000000000) := imul_nn (422136891/10000000000) (462199537/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5510586517/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2404178277/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3444111979/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35142123323/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp108 rp109 h1 h2
  have hx15 : (3180877/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3180877/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3113/1024) (6835/1048576) (by norm_num) hx15
  have hc15 : (-1244385863/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994165903/1000000000) := cos_encl2 _ (3113/1024) (isub (-1244385863/1250000000) (-994165903/1000000000) (imul_py (-9948478643/10000000000) (-9948267291/10000000000) pt79.1 hd15.1 (by norm_num)) (imul_px (-6608261/10000000000) (6608261/10000000000) pt79.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (237230477/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1078639057/10000000000) := sin_encl2 _ (3113/1024) (iadd (237230477/2500000000) (1078639057/10000000000) (imul_nn (1013769713/10000000000) (253447813/2500000000) pt79.2 hd15.1 (by norm_num)) (imul_nx (-12969561/2000000000) (12969561/2000000000) pt79.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-301540103/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-471726329/2000000000) := imul_px (-301540103/1250000000) (-471726329/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (225129149/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (65344067/2500000000) := imul_nn (225129149/10000000000) (65344067/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-7922907341/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-7166988199/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34666248939/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35403499591/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp111 rp112 h1 h2
  have hx16 : (1628525/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1635475/524288) := imul_nn (1628525/524288) (1635475/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6375/2048) (3475/524288) (by norm_num) hx16
  have hc16 : (-1249720221/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9993725023/10000000000) := cos_encl2 _ (6375/2048) (isub (-1249720221/1250000000) (-9993725023/10000000000) (imul_py (-4997926589/5000000000) (-9995633613/10000000000) pt113.1 hd16.1 (by norm_num)) (imul_px (-190859/1000000000) (190859/1000000000) pt113.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (27712229/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (354209919/10000000000) := sin_encl2 _ (6375/2048) (iadd (27712229/1250000000) (354209919/10000000000) (imul_nn (35993839/1250000000) (287957039/10000000000) pt113.2 hd16.1 (by norm_num)) (imul_nx (-828161/125000000) (828161/125000000) pt113.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1171093369/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2291069939/10000000000) := imul_px (-1171093369/5000000000) (-2291069939/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1588263/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (82981151/10000000000) := imul_nn (1588263/312500000) (82981151/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-10265094079/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-4729029069/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6943414671/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17743240371/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp115 rp116 h1 h2
  have hx17 : (3328141/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3342195/1048576) := imul_nn (3328141/1048576) (3342195/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3257/1024) (7027/1048576) (by norm_num) hx17
  have hc17 : (-9994985789/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1248690753/1250000000) := cos_encl2 _ (3257/1024) (isub (-9994985789/10000000000) (-1248690753/1250000000) (imul_py (-312261503/312500000) (-9992143717/10000000000) pt114.1 hd17.1 (by norm_num)) (imul_nx (-2617693/10000000000) (2617693/10000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-228789119/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-64728473/2000000000) := sin_encl2 _ (3257/1024) (iadd (-228789119/5000000000) (-64728473/2000000000) (imul_py (-12206709/312500000) (-78121183/2000000000) pt114.2 hd17.1 (by norm_num)) (imul_nx (-1339271/200000000) (1339271/200000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-283549783/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1108762677/5000000000) := imul_px (-283549783/1250000000) (-1108762677/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-103849041/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-17960941/2500000000) := imul_px (-103849041/10000000000) (-17960941/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-12533492343/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2918895873/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (17306612157/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17707318489/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (5472929761/10000000000) (1194598489/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4847203483/1250000000) (39841466601/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-4820346311/1250000000) (-18848965509/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5687787137/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (2029132007/2500000000) := iadd (5687787137/10000000000) (2029132007/2500000000) (iadd (354004461/80000000) (22907229523/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7050089443/5000000000) (-1308030213/1000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-3375457587/2000000000) (-16224948897/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-1765433697/10000000000) (-305335997/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3346113999/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2781209751/5000000000) := isub (3346113999/10000000000) (2781209751/5000000000) (isub (2124770011/10000000000) (759397161/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5687787137/10000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3346113999/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (67/128) (17/32) (9/8) (1903825/8388608) (5687787137/10000000000) (3346113999/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (357/320) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (717/640) with g2 | g2
    · 
      rcases le_total σ (133/256) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (133/256) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (717/640) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (357/320) ≤ |s.im| → |s.im| ≤ (9/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c53
end EM

#print axioms EM.RB_T120_c53.zeta_ne_zero_rect
