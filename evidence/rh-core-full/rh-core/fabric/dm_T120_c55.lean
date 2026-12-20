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

namespace RB_T120_c55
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

theorem pt0 : ((7189160523/10000000000) ≤ Real.cos (787/1024) ∧ Real.cos (787/1024) ≤ (1797290131/2500000000)) ∧ ((3475484533/5000000000) ≤ Real.sin (787/1024) ∧ Real.sin (787/1024) ≤ (6950969067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3457358561/10000000000) ≤ Real.cos (1247/1024) ∧ Real.cos (1247/1024) ≤ (1728679281/5000000000)) ∧ ((9383318803/10000000000) ≤ Real.sin (1247/1024) ∧ Real.sin (1247/1024) ≤ (2345829701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((341685809/10000000000) ≤ Real.cos (3147/2048) ∧ Real.cos (3147/2048) ≤ (34168581/1000000000)) ∧ ((1998832167/2000000000) ≤ Real.sin (3147/2048) ∧ Real.sin (3147/2048) ≤ (2498540209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1058838659/5000000000) ≤ Real.cos (1827/1024) ∧ Real.cos (1827/1024) ≤ (-2117677317/10000000000)) ∧ ((1221650029/1250000000) ≤ Real.sin (1827/1024) ∧ Real.sin (1827/1024) ≤ (9773200233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2018382653/5000000000) ≤ Real.cos (1017/512) ∧ Real.cos (1017/512) ≤ (-807353061/2000000000)) ∧ ((4574508877/5000000000) ≤ Real.sin (1017/512) ∧ Real.sin (1017/512) ≤ (1829803551/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-276695611/500000000) ≤ Real.cos (2209/1024) ∧ Real.cos (2209/1024) ≤ (-5533912219/10000000000)) ∧ ((8329214581/10000000000) ≤ Real.sin (2209/1024) ∧ Real.sin (2209/1024) ≤ (4164607291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1675316717/2500000000) ≤ Real.cos (4721/2048) ∧ Real.cos (4721/2048) ≤ (-6701266867/10000000000)) ∧ ((1855616851/2500000000) ≤ Real.sin (4721/2048) ∧ Real.sin (4721/2048) ≤ (1484493481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7612501563/10000000000) ≤ Real.cos (4989/2048) ∧ Real.cos (4989/2048) ≤ (-3806250781/5000000000)) ∧ ((1621145813/2500000000) ≤ Real.sin (4989/2048) ∧ Real.sin (4989/2048) ≤ (6484583253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8315753467/10000000000) ≤ Real.cos (1307/512) ∧ Real.cos (1307/512) ≤ (-4157876733/5000000000)) ∧ ((5554119577/10000000000) ≤ Real.sin (1307/512) ∧ Real.sin (1307/512) ≤ (2777059789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1106780771/1250000000) ≤ Real.cos (1361/512) ∧ Real.cos (1361/512) ≤ (-8854246167/10000000000)) ∧ ((4647830117/10000000000) ≤ Real.sin (1361/512) ∧ Real.sin (1361/512) ≤ (2323915059/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((7168765533/10000000000) ≤ Real.cos (395/512) ∧ Real.cos (395/512) ≤ (3584382767/5000000000)) ∧ ((6972001199/10000000000) ≤ Real.sin (395/512) ∧ Real.sin (395/512) ≤ (17430003/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((3406910249/10000000000) ≤ Real.cos (2505/2048) ∧ Real.cos (2505/2048) ≤ (13627641/40000000)) ∧ ((9401753163/10000000000) ≤ Real.sin (2505/2048) ∧ Real.sin (2505/2048) ≤ (2350438291/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((273358899/10000000000) ≤ Real.cos (3161/2048) ∧ Real.cos (3161/2048) ≤ (2733589/100000000)) ∧ ((9996263047/10000000000) ≤ Real.sin (3161/2048) ∧ Real.sin (3161/2048) ≤ (1249532881/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-1096982521/5000000000) ≤ Real.cos (1835/1024) ∧ Real.cos (1835/1024) ≤ (-2193965041/10000000000)) ∧ ((9756357793/10000000000) ≤ Real.sin (1835/1024) ∧ Real.sin (1835/1024) ≤ (4878178897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-112218919/200000000) ≤ Real.cos (4437/2048) ∧ Real.cos (4437/2048) ≤ (-5610945949/10000000000)) ∧ ((827751687/1000000000) ≤ Real.sin (4437/2048) ∧ Real.sin (4437/2048) ≤ (8277516871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-6773431211/10000000000) ≤ Real.cos (4741/2048) ∧ Real.cos (4741/2048) ≤ (-677343121/1000000000)) ∧ ((7356672457/10000000000) ≤ Real.sin (4741/2048) ∧ Real.sin (4741/2048) ≤ (3678336229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-7678592511/10000000000) ≤ Real.cos (2505/1024) ∧ Real.cos (2505/1024) ≤ (-767859251/1000000000)) ∧ ((3203092921/5000000000) ≤ Real.sin (2505/1024) ∧ Real.sin (2505/1024) ≤ (6406185843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-4187467961/5000000000) ≤ Real.cos (2625/1024) ∧ Real.cos (2625/1024) ≤ (-8374935921/10000000000)) ∧ ((5464471457/10000000000) ≤ Real.sin (2625/1024) ∧ Real.sin (2625/1024) ≤ (2732235729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-1113235503/1250000000) ≤ Real.cos (5467/2048) ∧ Real.cos (5467/2048) ≤ (-8905884023/10000000000)) ∧ ((181924071/400000000) ≤ Real.sin (5467/2048) ∧ Real.sin (5467/2048) ≤ (284256361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((717897073/1000000000) ≤ Real.cos (1577/2048) ∧ Real.cos (1577/2048) ≤ (7178970731/10000000000)) ∧ ((6961492601/10000000000) ≤ Real.sin (1577/2048) ∧ Real.sin (1577/2048) ≤ (3480746301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((3429853571/10000000000) ≤ Real.cos (625/512) ∧ Real.cos (625/512) ≤ (857463393/2500000000)) ∧ ((3757363/4000000) ≤ Real.sin (625/512) ∧ Real.sin (625/512) ≤ (9393407501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((6150483/200000000) ≤ Real.cos (1577/1024) ∧ Real.cos (1577/1024) ≤ (307524151/10000000000)) ∧ ((4997635163/5000000000) ≤ Real.sin (1577/1024) ∧ Real.sin (1577/1024) ≤ (9995270327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-538959407/2500000000) ≤ Real.cos (1831/1024) ∧ Real.cos (1831/1024) ≤ (-2155837627/10000000000)) ∧ ((1220606689/1250000000) ≤ Real.sin (1831/1024) ∧ Real.sin (1831/1024) ≤ (9764853513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-2038465921/5000000000) ≤ Real.cos (4077/2048) ∧ Real.cos (4077/2048) ≤ (-4076931841/10000000000)) ∧ ((9131189777/10000000000) ≤ Real.sin (4077/2048) ∧ Real.sin (4077/2048) ≤ (4565594889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-5570461661/10000000000) ≤ Real.cos (4427/2048) ∧ Real.cos (4427/2048) ≤ (-278523083/500000000)) ∧ ((8304815283/10000000000) ≤ Real.sin (4427/2048) ∧ Real.sin (4427/2048) ≤ (2076203821/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-1684357339/2500000000) ≤ Real.cos (4731/2048) ∧ Real.cos (4731/2048) ≤ (-1347485871/2000000000)) ∧ ((3694829011/5000000000) ≤ Real.sin (4731/2048) ∧ Real.sin (4731/2048) ≤ (7389658023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-3822036847/5000000000) ≤ Real.cos (4999/2048) ∧ Real.cos (4999/2048) ≤ (-7644073693/10000000000)) ∧ ((5036981/7812500) ≤ Real.sin (4999/2048) ∧ Real.sin (4999/2048) ≤ (6447335681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-521591567/625000000) ≤ Real.cos (5239/2048) ∧ Real.cos (5239/2048) ≤ (-8345465071/10000000000)) ∧ ((2754687493/5000000000) ≤ Real.sin (5239/2048) ∧ Real.sin (5239/2048) ≤ (5509374987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-8881327399/10000000000) ≤ Real.cos (341/128) ∧ Real.cos (341/128) ≤ (-4440663699/5000000000)) ∧ ((114896757/250000000) ≤ Real.sin (341/128) ∧ Real.sin (341/128) ≤ (4595870281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-1856697689/2000000000) ≤ Real.cos (2827/1024) ∧ Real.cos (2827/1024) ≤ (-2320872111/2500000000)) ∧ ((3717101329/10000000000) ≤ Real.sin (2827/1024) ∧ Real.sin (2827/1024) ≤ (371710133/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((3572446811/5000000000) ≤ Real.cos (1587/2048) ∧ Real.cos (1587/2048) ≤ (7144893623/10000000000)) ∧ ((6996463043/10000000000) ≤ Real.sin (1587/2048) ∧ Real.sin (1587/2048) ≤ (1749115761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((168048141/500000000) ≤ Real.cos (2515/2048) ∧ Real.cos (2515/2048) ≤ (3360962821/10000000000)) ∧ ((2354569081/2500000000) ≤ Real.sin (2515/2048) ∧ Real.sin (2515/2048) ≤ (376731053/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((13118811/625000000) ≤ Real.cos (1587/1024) ∧ Real.cos (1587/1024) ≤ (209900977/10000000000)) ∧ ((2499449209/2500000000) ≤ Real.sin (1587/1024) ∧ Real.sin (1587/1024) ≤ (9997796837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-283170407/1250000000) ≤ Real.cos (3685/2048) ∧ Real.cos (3685/2048) ≤ (-453072651/2000000000)) ∧ ((2435006793/2500000000) ≤ Real.sin (3685/2048) ∧ Real.sin (3685/2048) ≤ (9740027173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2094045021/5000000000) ≤ Real.cos (2051/1024) ∧ Real.cos (2051/1024) ≤ (-4188090041/10000000000)) ∧ ((9080743461/10000000000) ≤ Real.sin (2051/1024) ∧ Real.sin (2051/1024) ≤ (4540371731/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-6844949593/10000000000) ≤ Real.cos (4761/2048) ∧ Real.cos (4761/2048) ≤ (-855618699/1250000000)) ∧ ((911271991/1250000000) ≤ Real.sin (4761/2048) ∧ Real.sin (4761/2048) ≤ (7290175929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-7743876119/10000000000) ≤ Real.cos (5031/2048) ∧ Real.cos (5031/2048) ≤ (-3871938059/5000000000)) ∧ ((1581778719/2500000000) ≤ Real.sin (5031/2048) ∧ Real.sin (5031/2048) ≤ (6327114877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-8956398651/10000000000) ≤ Real.cos (2745/1024) ∧ Real.cos (2745/1024) ≤ (-179127973/200000000)) ∧ ((2223899909/5000000000) ≤ Real.sin (2745/1024) ∧ Real.sin (2745/1024) ≤ (4447799819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-4672827193/5000000000) ≤ Real.cos (5689/2048) ∧ Real.cos (5689/2048) ≤ (-1869130877/2000000000)) ∧ ((711582577/2000000000) ≤ Real.sin (5689/2048) ∧ Real.sin (5689/2048) ≤ (1778956443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-9627187531/10000000000) ≤ Real.cos (5873/2048) ∧ Real.cos (5873/2048) ≤ (-962718753/1000000000)) ∧ ((541008697/2000000000) ≤ Real.sin (5873/2048) ∧ Real.sin (5873/2048) ≤ (1352521743/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((1655164069/5000000000) ≤ Real.cos (1263/1024) ∧ Real.cos (1263/1024) ≤ (3310328139/10000000000)) ∧ ((9436192431/10000000000) ≤ Real.sin (1263/1024) ∧ Real.sin (1263/1024) ≤ (589762027/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((36608649/2500000000) ≤ Real.cos (3187/2048) ∧ Real.cos (3187/2048) ≤ (146434597/10000000000)) ∧ ((9998927787/10000000000) ≤ Real.sin (3187/2048) ∧ Real.sin (3187/2048) ≤ (2499731947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-1168319973/5000000000) ≤ Real.cos (925/512) ∧ Real.cos (925/512) ≤ (-467327989/2000000000)) ∧ ((4861587029/5000000000) ≤ Real.sin (925/512) ∧ Real.sin (925/512) ≤ (9723174059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-4267738477/10000000000) ≤ Real.cos (515/256) ∧ Real.cos (515/256) ≤ (-1066934619/2500000000)) ∧ ((9043583819/10000000000) ≤ Real.sin (515/256) ∧ Real.sin (515/256) ≤ (452179191/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-1728953799/2500000000) ≤ Real.cos (4781/2048) ∧ Real.cos (4781/2048) ≤ (-1383163039/2000000000)) ∧ ((45143651/62500000) ≤ Real.sin (4781/2048) ∧ Real.sin (4781/2048) ≤ (7222984161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-7808345523/10000000000) ≤ Real.cos (1263/512) ∧ Real.cos (1263/512) ≤ (-3904172761/5000000000)) ∧ ((3123689333/5000000000) ≤ Real.sin (1263/512) ∧ Real.sin (1263/512) ≤ (6247378667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-9005783677/10000000000) ≤ Real.cos (5513/2048) ∧ Real.cos (5513/2048) ≤ (-2251445919/2500000000)) ∧ ((2173468447/5000000000) ≤ Real.sin (5513/2048) ∧ Real.sin (5513/2048) ≤ (869387379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-293334563/312500000) ≤ Real.cos (5713/2048) ∧ Real.cos (5713/2048) ≤ (-1877341203/2000000000)) ∧ ((431018963/1250000000) ≤ Real.sin (5713/2048) ∧ Real.sin (5713/2048) ≤ (689630341/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-1931645099/2000000000) ≤ Real.cos (5897/2048) ∧ Real.cos (5897/2048) ≤ (-4829112747/5000000000)) ∧ ((103681669/400000000) ≤ Real.sin (5897/2048) ∧ Real.sin (5897/2048) ≤ (1296020863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((1426927447/2000000000) ≤ Real.cos (795/1024) ∧ Real.cos (795/1024) ≤ (1783659309/2500000000)) ∧ ((1401384337/2000000000) ≤ Real.sin (795/1024) ∧ Real.sin (795/1024) ≤ (3503460843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((3333355829/10000000000) ≤ Real.cos (2521/2048) ∧ Real.cos (2521/2048) ≤ (333335583/1000000000)) ∧ ((4714041231/5000000000) ≤ Real.sin (2521/2048) ∧ Real.sin (2521/2048) ≤ (9428082463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((8786383/500000000) ≤ Real.cos (3181/2048) ∧ Real.cos (3181/2048) ≤ (175727661/10000000000)) ∧ ((999845587/1000000000) ≤ Real.sin (3181/2048) ∧ Real.sin (3181/2048) ≤ (9998455871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-2303392857/10000000000) ≤ Real.cos (3693/2048) ∧ Real.cos (3693/2048) ≤ (-287924107/1250000000)) ∧ ((9731103809/10000000000) ≤ Real.sin (3693/2048) ∧ Real.sin (3693/2048) ≤ (973110381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-1056988771/2500000000) ≤ Real.cos (4111/2048) ∧ Real.cos (4111/2048) ≤ (-4227955083/10000000000)) ∧ ((1132781393/1250000000) ≤ Real.sin (4111/2048) ∧ Real.sin (4111/2048) ≤ (1812450229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-572358721/1000000000) ≤ Real.cos (4465/2048) ∧ Real.cos (4465/2048) ≤ (-5723587209/10000000000)) ∧ ((8200033503/10000000000) ≤ Real.sin (4465/2048) ∧ Real.sin (4465/2048) ≤ (256251047/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-215014513/312500000) ≤ Real.cos (4771/2048) ∧ Real.cos (4771/2048) ≤ (-1376092883/2000000000)) ∧ ((145133331/200000000) ≤ Real.sin (4771/2048) ∧ Real.sin (4771/2048) ≤ (7256666551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2115473869/2500000000) ≤ Real.cos (5283/2048) ∧ Real.cos (5283/2048) ≤ (-338475819/400000000)) ∧ ((5328820223/10000000000) ≤ Real.sin (5283/2048) ∧ Real.sin (5283/2048) ≤ (5203926/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-4491153041/5000000000) ≤ Real.cos (2751/1024) ∧ Real.cos (2751/1024) ≤ (-8982306081/10000000000)) ∧ ((1098811217/2500000000) ≤ Real.sin (2751/1024) ∧ Real.sin (2751/1024) ≤ (4395244869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-1873268197/2000000000) ≤ Real.cos (5701/2048) ∧ Real.cos (5701/2048) ≤ (-1170792623/1250000000)) ∧ ((3503092429/10000000000) ≤ Real.sin (5701/2048) ∧ Real.sin (5701/2048) ≤ (350309243/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9642872043/10000000000) ≤ Real.cos (5885/2048) ∧ Real.cos (5885/2048) ≤ (-4821436021/5000000000)) ∧ ((2648588071/10000000000) ≤ Real.sin (5885/2048) ∧ Real.sin (5885/2048) ≤ (331073509/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-9829271101/10000000000) ≤ Real.cos (6055/2048) ∧ Real.cos (6055/2048) ≤ (-98292711/100000000)) ∧ ((1839953703/10000000000) ≤ Real.sin (6055/2048) ∧ Real.sin (6055/2048) ≤ (229994213/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-9941843063/10000000000) ≤ Real.cos (6213/2048) ∧ Real.cos (6213/2048) ≤ (-4970921531/5000000000)) ∧ ((43076797/400000000) ≤ Real.sin (6213/2048) ∧ Real.sin (6213/2048) ≤ (538459963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (177/160) ≤ t) (h4 : t ≤ (711/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (711/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (807735/1048576) := imul_nn (804041/1048576) (807735/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (787/1024) (1847/1048576) (by norm_num) hx2
  have hc2 : (7176905679/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1440280843/2000000000) := cos_encl2 _ (787/1024) (isub (7176905679/10000000000) (1440280843/2000000000) (imul_nn (718914937/1000000000) (1797290131/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-12243691/10000000000) (12243691/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (867286879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6963632317/10000000000) := sin_encl2 _ (787/1024) (iadd (867286879/1250000000) (6963632317/10000000000) (imul_nn (3475479141/5000000000) (6950969067/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-50653/40000000) (50653/40000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4939274371/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4983048299/10000000000) := imul_nn (4939274371/10000000000) (4983048299/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (149220571/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (602315103/1250000000) := imul_nn (149220571/312500000) (602315103/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14939274371/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14983048299/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (149220571/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (602315103/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1274079/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1279777/1048576) := imul_nn (1274079/1048576) (1279777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1247/1024) (2849/1048576) (by norm_num) hx3
  have hc3 : (3431851151/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (348285321/1000000000) := cos_encl2 _ (1247/1024) (isub (3431851151/10000000000) (348285321/1000000000) (imul_nn (3457345799/10000000000) (1728679281/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3186831/1250000000) (3186831/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4686945231/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (939271251/1000000000) := sin_encl2 _ (1247/1024) (iadd (4686945231/5000000000) (939271251/1000000000) (imul_nn (1172910521/1250000000) (2345829701/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4696853/5000000000) (4696853/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (379629649/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (971481721/5000000000) := imul_nn (379629649/2000000000) (971481721/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5184675253/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2619934853/5000000000) := imul_nn (5184675253/10000000000) (2619934853/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2104677827/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16926011741/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (398389341/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1005839053/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (803815/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (807449/524288) := imul_nn (803815/524288) (807449/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3147/2048) (1817/524288) (by norm_num) hx4
  have hc4 : (76761867/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (376322099/10000000000) := cos_encl2 _ (3147/2048) (isub (76761867/2500000000) (376322099/10000000000) (imul_nn (341683757/10000000000) (34168581/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34636289/10000000000) (34636289/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992916651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9995345001/10000000000) := sin_encl2 _ (3147/2048) (iadd (9992916651/10000000000) (9995345001/10000000000) (imul_nn (624631301/625000000) (2498540209/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-236833/2000000000) (236833/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (145431141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (90091847/5000000000) := imul_nn (145431141/10000000000) (90091847/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (295817713/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (598223631/1250000000) := imul_nn (295817713/625000000) (598223631/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16982853757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3421239087/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14692816933/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7422089789/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1866857/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1874839/1048576) := imul_nn (1866857/1048576) (1874839/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1827/1024) (3991/1048576) (by norm_num) hx5
  have hc5 : (-430975047/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2080464061/10000000000) := cos_encl2 _ (1827/1024) (isub (-430975047/2000000000) (-2080464061/10000000000) (imul_py (-1058838659/5000000000) (-1058830989/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37197917/10000000000) (37197917/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (244126733/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1956252071/2000000000) := sin_encl2 _ (1827/1024) (iadd (244126733/250000000) (1956252071/2000000000) (imul_nn (4886564721/5000000000) (9773200233/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4030061/5000000000) (4030061/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-916419763/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-873718553/10000000000) := imul_px (-916419763/10000000000) (-873718553/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2050485369/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (415974909/1000000000) := imul_nn (2050485369/5000000000) (415974909/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (8033216997/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8116238441/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18793787671/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4750982167/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2078407/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2087225/1048576) := imul_nn (2078407/1048576) (2087225/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1017/512) (4409/1048576) (by norm_num) hx6
  have hc6 : (-4075234639/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3998260287/10000000000) := cos_encl2 _ (1017/512) (isub (-4075234639/10000000000) (-3998260287/10000000000) (imul_py (-2018382653/5000000000) (-201836481/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38469333/10000000000) (38469333/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9131963287/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1833198269/2000000000) := sin_encl2 _ (1017/512) (iadd (9131963287/10000000000) (1833198269/2000000000) (imul_nn (9148936877/10000000000) (1829803551/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1697359/1000000000) (1697359/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-393278277/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-380486037/2500000000) := imul_px (-393278277/2500000000) (-380486037/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1738048187/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3538235809/10000000000) := imul_nn (1738048187/5000000000) (3538235809/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7246660443/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7355266367/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4453976809/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22542164477/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1128615/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1133401/524288) := imul_nn (1128615/524288) (1133401/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2209/1024) (2393/524288) (by norm_num) hx7
  have hc7 : (-1392982283/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5495837663/10000000000) := cos_encl2 _ (2209/1024) (isub (-1392982283/2500000000) (-5495837663/10000000000) (imul_py (-276695611/500000000) (-221354183/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2376057/625000000) (2376057/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1660773893/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8354472937/10000000000) := sin_encl2 _ (2209/1024) (iadd (1660773893/2000000000) (8354472937/10000000000) (imul_nn (416456391/500000000) (4164607291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5051671/2000000000) (5051671/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1981743321/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-60162107/312500000) := imul_px (-1981743321/10000000000) (-60162107/312500000) hp7 hc7 (by norm_num)
  have hi7 : (145441933/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1485699167/5000000000) := imul_nn (145441933/500000000) (1485699167/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2502315513/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1278534531/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5035744541/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25513562811/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2411957/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2422347/1048576) := imul_nn (2411957/1048576) (2422347/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4721/2048) (5195/1048576) (by norm_num) hx8
  have hc8 : (-6738040281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6664411211/10000000000) := cos_encl2 _ (4721/2048) (isub (-6738040281/10000000000) (-6664411211/10000000000) (imul_py (-1675316717/2500000000) (-418824039/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36773413/10000000000) (36773413/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (230911749/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7455667747/10000000000) := sin_encl2 _ (4721/2048) (iadd (230911749/312500000) (7455667747/10000000000) (imul_nn (742237631/1000000000) (1484493481/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-16600171/5000000000) (16600171/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1116187767/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1086199637/5000000000) := imul_px (-1116187767/5000000000) (-1086199637/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2408650967/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2470132201/10000000000) := imul_nn (2408650967/10000000000) (2470132201/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10279202031/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2653236509/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3448421709/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6995923753/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (159297/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (159999/65536) := imul_nn (159297/65536) (159999/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4989/2048) (351/65536) (by norm_num) hx9
  have hc9 : (-7647231921/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7577662021/10000000000) := cos_encl2 _ (4989/2048) (isub (-7647231921/10000000000) (-7577662021/10000000000) (imul_py (-7612501563/10000000000) (-7612392379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17365179/5000000000) (17365179/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6443718943/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631338639/2500000000) := sin_encl2 _ (4989/2048) (iadd (6443718943/10000000000) (1631338639/2500000000) (imul_nn (3242245123/5000000000) (6484583253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-40771303/10000000000) (40771303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-59498101/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-463626983/2000000000) := imul_px (-59498101/250000000) (-463626983/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (985621279/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (507695083/2500000000) := imul_nn (985621279/5000000000) (507695083/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (7899277991/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8294811121/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2955861623/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1875904709/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2682503/1048576) := imul_nn (2670969/1048576) (2682503/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1307/512) (5767/1048576) (by norm_num) hx10
  have hc10 : (-1669260047/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285080929/10000000000) := cos_encl2 _ (1307/512) (isub (-1669260047/2000000000) (-8285080929/10000000000) (imul_py (-8315753467/10000000000) (-8315627697/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1909173/625000000) (1909173/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5508300263/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (559985489/1000000000) := sin_encl2 _ (1307/512) (iadd (5508300263/10000000000) (559985489/1000000000) (imul_nn (222161423/400000000) (2777059789/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2858457/625000000) (2858457/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1228044737/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2394605957/10000000000) := imul_px (-1228044737/5000000000) (-2394605957/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (796021713/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1647885203/10000000000) := imul_nn (796021713/5000000000) (1647885203/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (5443188517/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1475051291/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3893832457/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31662360547/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1390671/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1396657/524288) := imul_nn (1390671/524288) (1396657/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1361/512) (2993/524288) (by norm_num) hx11
  have hc11 : (-8880779211/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8827568847/10000000000) := cos_encl2 _ (1361/512) (isub (-8880779211/10000000000) (-8827568847/10000000000) (imul_py (-1106780771/1250000000) (-885410189/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-26533043/10000000000) (26533043/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (919441639/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (939675261/2000000000) := sin_encl2 _ (1361/512) (iadd (919441639/2000000000) (939675261/2000000000) (imul_nn (2323877191/5000000000) (2323915059/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-50546187/10000000000) (50546187/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2484342311/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-302952927/1250000000) := imul_px (-2484342311/10000000000) (-302952927/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1262171003/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (657170659/5000000000) := imul_nn (1262171003/10000000000) (657170659/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1479423103/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (869145437/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32412830659/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6595340373/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-325929539/2000000000) (-1363843173/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (8964173479/2500000000) (36635054729/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-27327765421/10000000000) (-3332482197/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (8624101/12500000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (430567699/500000000) := iadd (8624101/12500000) (430567699/500000000) (iadd (34227046221/10000000000) (8817802889/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (654644723/2000000000) (965566259/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-15457829/10000000) (-14940289131/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (13883881033/10000000000) (7228877249/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (469469781/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5436213003/10000000000) := isub (469469781/1250000000) (5436213003/10000000000) (isub (9106756373/5000000000) (4830023509/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8624101/12500000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (469469781/1250000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (17/32) (69/128) (711/640) (4693321/16777216) (8624101/12500000) (469469781/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (711/640) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (711/640) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (100883/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100883/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (395/512) (237/131072) (by norm_num) hx2
  have hc2 : (7156147273/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3590686037/5000000000) := cos_encl2 _ (395/512) (isub (7156147273/10000000000) (3590686037/5000000000) (imul_nn (7168753813/10000000000) (3584382767/5000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-630327/500000000) (630327/500000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6959027479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3492481761/5000000000) := sin_encl2 _ (395/512) (iadd (6959027479/10000000000) (3492481761/5000000000) (imul_nn (6971989801/10000000000) (17430003/25000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-6481161/5000000000) (6481161/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2462494033/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4969186957/10000000000) := imul_nn (2462494033/5000000000) (4969186957/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (598665839/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (241664053/500000000) := imul_nn (598665839/1250000000) (241664053/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7462494033/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14969186957/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (598665839/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (241664053/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (39993/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (40167/32768) := imul_nn (39993/32768) (40167/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2505/2048) (87/32768) (by norm_num) hx3
  have hc3 : (338193631/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3431872181/10000000000) := cos_encl2 _ (2505/2048) (isub (338193631/1000000000) (3431872181/10000000000) (imul_nn (3406898241/10000000000) (13627641/40000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-24961931/10000000000) (24961931/10000000000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4696337289/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9410798611/10000000000) := sin_encl2 _ (2505/2048) (iadd (4696337289/5000000000) (9410798611/10000000000) (imul_nn (376068801/400000000) (2350438291/2500000000) pt31.2 hd3.1 (by norm_num)) (imul_px (-9045447/10000000000) (9045447/10000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (233817559/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (239315361/1250000000) := imul_nn (233817559/1250000000) (239315361/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (51950647/100000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1312489829/2500000000) := imul_nn (51950647/100000000) (1312489829/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8397764269/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3376741969/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2496097853/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1260405047/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1614897/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1621967/1048576) := imul_nn (1614897/1048576) (1621967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3161/2048) (3535/1048576) (by norm_num) hx4
  have hc4 : (59914389/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (307058689/10000000000) := cos_encl2 _ (3161/2048) (isub (59914389/2500000000) (307058689/10000000000) (imul_nn (54671469/2000000000) (2733589/100000000) pt32.1 hd4.1 (by norm_num)) (imul_px (-33699789/10000000000) (33699789/10000000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4997642341/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997184607/10000000000) := sin_encl2 _ (3161/2048) (iadd (4997642341/5000000000) (9997184607/10000000000) (imul_nn (9996206241/10000000000) (1249532881/1250000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-921559/10000000000) (921559/10000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (28378081/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (147020249/10000000000) := imul_nn (28378081/2500000000) (147020249/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1183551253/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2393334927/5000000000) := imul_nn (1183551253/2500000000) (2393334927/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8454520431/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8515365047/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1839824553/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1486991023/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (937419/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (941621/524288) := imul_nn (937419/524288) (941621/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1835/1024) (2101/524288) (by norm_num) hx5
  have hc5 : (-6978319/31250000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1077425193/5000000000) := cos_encl2 _ (1835/1024) (isub (-6978319/31250000) (-1077425193/5000000000) (imul_py (-1096982521/5000000000) (-68560857/312500000) pt33.1 hd5.1 (by norm_num)) (imul_px (-19548519/5000000000) (19548519/5000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2436871873/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9765149757/10000000000) := sin_encl2 _ (1835/1024) (iadd (2436871873/2500000000) (9765149757/10000000000) (imul_nn (1951255891/2000000000) (4878178897/5000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-8791963/10000000000) (8791963/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-949670863/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-904958079/10000000000) := imul_px (-949670863/10000000000) (-904958079/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (511698377/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (259556101/625000000) := imul_nn (511698377/1250000000) (259556101/625000000) hp5 hs5 (by norm_num)
  have hS5 : (15959369999/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3225154403/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (235152293/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9511403923/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (65219/32768) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (65501/32768) := imul_nn (65219/32768) (65501/32768) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4085/2048) (141/32768) (by norm_num) hx6
  have hc6 : (-1037947961/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-814661759/2000000000) := cos_encl2 _ (4085/2048) (isub (-1037947961/2500000000) (-814661759/2000000000) (imul_py (-4112569357/10000000000) (-2056265641/5000000000) pt34.1 hd6.1 (by norm_num)) (imul_px (-39222487/10000000000) (39222487/10000000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (142147093/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1141611367/1250000000) := sin_encl2 _ (4085/2048) (iadd (142147093/156250000) (1141611367/1250000000) (imul_nn (36460441/40000000) (4557597319/5000000000) pt34.2 hd6.1 (by norm_num)) (imul_nx (-8848149/5000000000) (8848149/5000000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-100166597/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-775255741/5000000000) := imul_px (-100166597/625000000) (-775255741/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1731472557/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1762729231/5000000000) := imul_nn (1731472557/5000000000) (1762729231/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14356704447/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14575260533/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11137564277/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5637066577/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2266795/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2276693/1048576) := imul_nn (2266795/1048576) (2276693/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4437/2048) (4949/1048576) (by norm_num) hx7
  have hc7 : (-565001363/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785907887/5000000000) := cos_encl2 _ (4437/2048) (isub (-565001363/1000000000) (-2785907887/5000000000) (imul_py (-112218919/200000000) (-2805441727/5000000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-244173/62500000) (244173/62500000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8250942501/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1660799809/2000000000) := sin_encl2 _ (4437/2048) (iadd (8250942501/10000000000) (1660799809/2000000000) (imul_nn (331096987/400000000) (8277516871/10000000000) pt35.2 hd7.1 (by norm_num)) (imul_nx (-13241087/5000000000) (13241087/5000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-251189411/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-975901247/5000000000) := imul_px (-251189411/1250000000) (-975901247/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (722574597/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2953446509/10000000000) := imul_nn (722574597/2500000000) (2953446509/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12347189159/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12623458039/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12582713471/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25501712817/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (302777/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (302777/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4741/2048) (647/131072) (by norm_num) hx8
  have hc8 : (-851218169/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6737034547/10000000000) := cos_encl2 _ (4741/2048) (isub (-851218169/1250000000) (-6737034547/10000000000) (imul_py (-6773431211/10000000000) (-423334293/625000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-36314141/10000000000) (36314141/10000000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3661573847/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7390107593/10000000000) := sin_encl2 _ (4741/2048) (iadd (3661573847/5000000000) (7390107593/10000000000) (imul_nn (7356582829/10000000000) (3678336229/5000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-6687027/2000000000) (6687027/2000000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2256132093/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-439214463/2000000000) := imul_px (-2256132093/10000000000) (-439214463/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2387127719/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2448411511/10000000000) := imul_nn (2387127719/10000000000) (2448411511/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (5045528533/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2606846431/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27552554661/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3493765541/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (39993/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (40167/16384) := imul_nn (39993/16384) (40167/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2505/1024) (87/16384) (by norm_num) hx9
  have hc9 : (-3856304867/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7644467031/10000000000) := cos_encl2 _ (2505/1024) (isub (-3856304867/5000000000) (-7644467031/10000000000) (imul_py (-7678592511/10000000000) (-3839242127/5000000000) pt37.1 hd9.1 (by norm_num)) (imul_px (-34017223/10000000000) (34017223/10000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1591330437/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (322347981/500000000) := sin_encl2 _ (2505/1024) (iadd (1591330437/2500000000) (322347981/500000000) (imul_nn (256243821/400000000) (6406185843/10000000000) pt37.2 hd9.1 (by norm_num)) (imul_nx (-40773777/10000000000) (40773777/10000000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2400270517/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2338571697/10000000000) := imul_px (-2400270517/10000000000) (-2338571697/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1947259531/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2006382747/10000000000) := imul_nn (1947259531/10000000000) (2006382747/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7690786549/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8088814027/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1843738387/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1198260283/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1341143/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1346857/524288) := imul_nn (1341143/524288) (1346857/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2625/1024) (2857/524288) (by norm_num) hx10
  have hc10 : (-52529459/62500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1043129257/1250000000) := cos_encl2 _ (2625/1024) (isub (-52529459/62500000) (-1043129257/1250000000) (imul_py (-4187467961/5000000000) (-4187405787/5000000000) pt38.1 hd10.1 (by norm_num)) (imul_px (-14888759/5000000000) (14888759/5000000000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2709376413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1102021791/2000000000) := sin_encl2 _ (2625/1024) (iadd (2709376413/5000000000) (1102021791/2000000000) (imul_nn (5464390323/10000000000) (2732235729/5000000000) pt38.2 hd10.1 (by norm_num)) (imul_nx (-45637497/10000000000) (45637497/10000000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1236639447/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-482386797/2000000000) := imul_px (-1236639447/5000000000) (-482386797/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (313232373/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (405368853/2500000000) := imul_nn (313232373/2000000000) (405368853/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1043501531/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2838440021/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31065976057/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31577982487/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2793107/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805101/1048576) := imul_nn (2793107/1048576) (2805101/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5467/2048) (5997/1048576) (by norm_num) hx11
  have hc11 : (-8931895459/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1109965867/1250000000) := cos_encl2 _ (5467/2048) (isub (-8931895459/10000000000) (-1109965867/1250000000) (imul_py (-1113235503/1250000000) (-8905738371/10000000000) pt39.1 hd11.1 (by norm_num)) (imul_px (-5202287/2000000000) (5202287/2000000000) pt39.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2248546497/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2299518087/5000000000) := sin_encl2 _ (5467/2048) (iadd (2248546497/5000000000) (2299518087/5000000000) (imul_nn (4441433/9765625) (284256361/625000000) pt39.2 hd11.1 (by norm_num)) (imul_nx (-25467199/5000000000) (25467199/5000000000) pt39.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2498641761/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-152371469/625000000) := imul_px (-2498641761/10000000000) (-152371469/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1234684211/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1286551539/10000000000) := imul_nn (1234684211/10000000000) (1286551539/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1359432947/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1619468269/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8075165067/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16432267013/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (2894673/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907311/1048576) := imul_nn (2894673/1048576) (2907311/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2833/1024) (6319/1048576) (by norm_num) hx12
  have hc12 : (-1865436183/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4641433911/5000000000) := cos_encl2 _ (2833/1024) (isub (-1865436183/2000000000) (-4641433911/5000000000) (imul_py (-186102177/200000000) (-9304939887/10000000000) pt40.1 hd12.1 (by norm_num)) (imul_px (-4414413/2000000000) (4414413/2000000000) pt40.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721300161/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3718717473/10000000000) := sin_encl2 _ (2833/1024) (iadd (721300161/2000000000) (3718717473/10000000000) (imul_nn (732515177/2000000000) (3662642393/10000000000) pt40.2 hd12.1 (by norm_num)) (imul_nx (-1401877/250000000) (1401877/250000000) pt40.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2491354849/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-48636887/200000000) := imul_px (-2491354849/10000000000) (-48636887/200000000) hp12 hc12 (by norm_num)
  have hi12 : (94479947/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (248323821/2500000000) := imul_nn (94479947/1000000000) (248323821/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (45502209/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (201773047/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16622729869/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3385782931/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-23645279/625000000) (-26217093/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36933627927/10000000000) (4721580103/1250000000) hT hI12 (by norm_num)
  have e3 := icmul (-7474064547/2500000000) (-145910661/50000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (266361811/400000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2121410063/2500000000) := iadd (266361811/400000000) (2121410063/2500000000) (iadd (36555303463/10000000000) (9416943113/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (252750551/10000000000) (900412223/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1587085749/1000000000) (-15324079097/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (283439841/250000000) (744971463/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (22858039/62500000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5433676073/10000000000) := isub (22858039/62500000) (5433676073/10000000000) (isub (973551853/625000000) (16771269713/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (266361811/400000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (22858039/62500000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (17/32) (69/128) (357/320) (4481311/16777216) (266361811/400000000) (22858039/62500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (177/160) ≤ t) (h4 : t ≤ (357/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (357/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2 : (100499/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (101357/131072) := imul_nn (100499/131072) (101357/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1577/2048) (429/131072) (by norm_num) hx2
  have hc2 : (178903681/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900219471/1250000000) := cos_encl2 _ (1577/2048) (isub (178903681/250000000) (900219471/1250000000) (imul_nn (7178932277/10000000000) (7178970731/10000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-22785037/10000000000) (22785037/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1734489617/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6984989447/10000000000) := sin_encl2 _ (1577/2048) (iadd (1734489617/2500000000) (6984989447/10000000000) (imul_nn (6961455313/10000000000) (3480746301/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-4699369/2000000000) (4699369/2000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4898390313/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4956378793/10000000000) := imul_nn (4898390313/10000000000) (4956378793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4749039869/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4807196283/10000000000) := imul_nn (4749039869/10000000000) (4807196283/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14898390313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14956378793/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4749039869/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4807196283/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (159297/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (160703/131072) := imul_nn (159297/131072) (160703/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (625/512) (703/131072) (by norm_num) hx3
  have hc3 : (3379423031/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3480234779/10000000000) := cos_encl2 _ (625/512) (isub (3379423031/10000000000) (3480234779/10000000000) (imul_nn (1714902119/5000000000) (857463393/2500000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-50381207/10000000000) (50381207/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9374876493/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9411803399/10000000000) := sin_encl2 _ (625/512) (iadd (9374876493/10000000000) (9411803399/10000000000) (imul_nn (9393272391/10000000000) (9393407501/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-9197949/5000000000) (9197949/5000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (370635287/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (962455073/5000000000) := imul_nn (370635287/2000000000) (962455073/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5140907203/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5205647609/10000000000) := imul_nn (5140907203/10000000000) (5205647609/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4187891687/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16881288939/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (154530423/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2503210973/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4 : (100499/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (101357/65536) := imul_nn (100499/65536) (101357/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1577/1024) (429/65536) (by norm_num) hx4
  have hc4 : (60522079/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93238349/2500000000) := cos_encl2 _ (1577/1024) (isub (60522079/2500000000) (93238349/2500000000) (imul_nn (307517561/10000000000) (307524151/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-13085849/2000000000) (13085849/2000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1998608623/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997283387/10000000000) := sin_encl2 _ (1577/1024) (iadd (1998608623/2000000000) (9997283387/10000000000) (imul_nn (399802247/400000000) (9995270327/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-100653/500000000) (100653/500000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (113428481/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (17664719/1000000000) := imul_nn (113428481/10000000000) (17664719/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2341078911/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4735154667/10000000000) := imul_nn (2341078911/5000000000) (4735154667/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16864995229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17057936129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7286052447/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14747998559/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5 : (1866927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1882961/1048576) := imul_nn (1866927/1048576) (1882961/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1831/1024) (8017/1048576) (by norm_num) hx5
  have hc5 : (-2230495861/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2081116383/10000000000) := cos_encl2 _ (1831/1024) (isub (-2230495861/10000000000) (-2081116383/10000000000) (imul_py (-538959407/2500000000) (-269471827/1250000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-74658233/10000000000) (74658233/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (487404271/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9781336201/10000000000) := sin_encl2 _ (1831/1024) (iadd (487404271/500000000) (9781336201/10000000000) (imul_nn (2441142027/2500000000) (9764853513/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-128771/78125000) (128771/78125000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-234181767/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-8630719/100000000) := imul_px (-234181767/2500000000) (-8630719/100000000) hp5 hc5 (by norm_num)
  have hi5 : (4042685301/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4107805147/10000000000) := imul_nn (4042685301/10000000000) (4107805147/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15928268161/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16194864229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3722958039/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9427901853/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (1039209/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1048215/524288) := imul_nn (1039209/524288) (1048215/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4077/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-2077678861/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-999588897/2500000000) := cos_encl2 _ (4077/2048) (isub (-2077678861/5000000000) (-999588897/2500000000) (imul_py (-2038465921/5000000000) (-1019195367/2500000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-1960647/250000000) (1960647/250000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9095837069/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4583102847/5000000000) := sin_encl2 _ (4077/2048) (iadd (9095837069/10000000000) (4583102847/5000000000) (imul_nn (1826170597/2000000000) (4565594889/5000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-8753979/2500000000) (8753979/2500000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-197718097/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1500823993/10000000000) := imul_px (-197718097/1250000000) (-1500823993/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1707108111/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3489133533/10000000000) := imul_nn (1707108111/5000000000) (3489133533/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2869304677/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3673510059/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22029006417/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22344937239/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (282111/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (284545/131072) := imul_nn (282111/131072) (284545/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4427/2048) (1217/131072) (by norm_num) hx7
  have hc7 : (-88243307/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1373277889/2500000000) := cos_encl2 _ (4427/2048) (isub (-88243307/156250000) (-1373277889/2500000000) (imul_py (-5570461661/10000000000) (-5570221543/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-77109987/10000000000) (77109987/10000000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8252735713/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8356536871/10000000000) := sin_encl2 _ (4427/2048) (iadd (8252735713/10000000000) (8356536871/10000000000) (imul_nn (83044573/100000000) (2076203821/2500000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-51721587/10000000000) (51721587/10000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-989170699/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1895200913/10000000000) := imul_px (-989170699/5000000000) (-1895200913/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (569462029/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2927290501/10000000000) := imul_nn (569462029/2000000000) (2927290501/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12368181987/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12798839323/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12438158281/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1263611387/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8 : (301497/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (304071/131072) := imul_nn (301497/131072) (304071/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4731/2048) (1287/131072) (by norm_num) hx8
  have hc8 : (-1702497159/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1332909057/2000000000) := cos_encl2 _ (4731/2048) (isub (-1702497159/2500000000) (-1332909057/2000000000) (imul_py (-1684357339/2500000000) (-1347420913/2000000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-906991/125000000) (906991/125000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1830786691/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (149116261/200000000) := sin_encl2 _ (4731/2048) (iadd (1830786691/2500000000) (149116261/200000000) (imul_nn (7389301791/10000000000) (7389658023/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-66155027/10000000000) (66155027/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2219855203/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2137435201/10000000000) := imul_px (-2219855203/10000000000) (-2137435201/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (146791257/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2430374891/10000000000) := imul_nn (146791257/625000000) (2430374891/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (79283803/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5330702061/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13612488337/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27702602631/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (159289/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (160647/65536) := imul_nn (159289/65536) (160647/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4999/2048) (679/65536) (by norm_num) hx9
  have hc9 : (-96385909/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-947108049/1250000000) := cos_encl2 _ (4999/2048) (isub (-96385909/125000000) (-947108049/1250000000) (imul_py (-3822036847/5000000000) (-3821831709/5000000000) pt64.1 hd9.1 (by norm_num)) (imul_px (-33399513/5000000000) (33399513/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3183895773/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1631633443/2500000000) := sin_encl2 _ (4999/2048) (iadd (3183895773/5000000000) (1631633443/2500000000) (imul_nn (6446989637/10000000000) (6447335681/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_nx (-79198091/10000000000) (79198091/10000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2358888619/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2278441771/10000000000) := imul_px (-2358888619/10000000000) (-2278441771/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (239357627/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (24957237/125000000) := imul_nn (239357627/1250000000) (24957237/125000000) hp9 hs9 (by norm_num)
  have hS9 : (1557887633/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8382962351/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2913983769/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29699181591/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10 : (2670969/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2693767/1048576) := imul_nn (2670969/1048576) (2693767/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5239/2048) (11399/1048576) (by norm_num) hx10
  have hc10 : (-4202678561/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8285079899/10000000000) := cos_encl2 _ (5239/2048) (isub (-4202678561/5000000000) (-8285079899/10000000000) (imul_py (-521591567/625000000) (-8344971949/10000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-1197841/200000000) (1197841/200000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5418326447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (87501531/156250000) := sin_encl2 _ (5239/2048) (iadd (5418326447/10000000000) (87501531/156250000) (imul_nn (1377262361/2500000000) (5509374987/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_nx (-90722997/10000000000) (90722997/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1214685721/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2351914121/10000000000) := imul_px (-1214685721/5000000000) (-2351914121/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1538118961/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (202322131/1250000000) := imul_nn (1538118961/10000000000) (202322131/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (5360066723/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (603104823/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30677956651/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31317758639/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11 : (2781527/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2805417/1048576) := imul_nn (2781527/1048576) (2805417/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (341/128) (11945/1048576) (by norm_num) hx11
  have hc11 : (-4466840949/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2207099159/2500000000) := cos_encl2 _ (341/128) (isub (-4466840949/5000000000) (-2207099159/2500000000) (imul_py (-8881327399/10000000000) (-1776150227/2000000000) pt70.1 hd11.1 (by norm_num)) (imul_px (-52354499/10000000000) (52354499/10000000000) pt70.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1123599799/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4697043163/10000000000) := sin_encl2 _ (341/128) (iadd (1123599799/2500000000) (4697043163/10000000000) (imul_nn (2297786039/5000000000) (4595870281/10000000000) pt70.2 hd11.1 (by norm_num)) (imul_nx (-50586441/5000000000) (50586441/5000000000) pt70.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-245275959/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2378865751/10000000000) := imul_px (-245275959/1000000000) (-2378865751/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (242208699/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1289582257/10000000000) := imul_nn (242208699/2000000000) (1289582257/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2907307133/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3652182479/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15944500073/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1018979403/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12 : (2882459/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2907237/1048576) := imul_nn (2882459/1048576) (2907237/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2827/1024) (12389/1048576) (by norm_num) hx12
  have hc12 : (-4663703131/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4619461329/5000000000) := cos_encl2 _ (2827/1024) (isub (-4663703131/5000000000) (-4619461329/5000000000) (imul_py (-1856697689/2000000000) (-371313619/400000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-43917817/10000000000) (43917817/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (721431361/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3826786407/10000000000) := sin_encl2 _ (2827/1024) (iadd (721431361/2000000000) (3826786407/10000000000) (imul_nn (1858420941/5000000000) (371710133/1000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-109685077/10000000000) (109685077/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2443514921/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2373798191/10000000000) := imul_px (-2443514921/10000000000) (-2373798191/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (185360623/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1002509103/10000000000) := imul_nn (185360623/2000000000) (1002509103/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (115948053/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (39949509/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32815803261/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33609849999/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13 : (743827/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (750189/262144) := imul_nn (743827/262144) (750189/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1459/512) (3181/262144) (by norm_num) hx13
  have hc13 : (-38446713/40000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9541114041/10000000000) := cos_encl2 _ (1459/512) (isub (-38446713/40000000) (-9541114041/10000000000) (imul_py (-2394187171/2500000000) (-9576043607/10000000000) pt76.1 hd13.1 (by norm_num)) (imul_px (-17464783/5000000000) (17464783/5000000000) pt76.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2762099777/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (46792669/156250000) := sin_encl2 _ (1459/512) (iadd (2762099777/10000000000) (46792669/156250000) (imul_nn (719577333/2500000000) (2878521261/10000000000) pt76.2 hd13.1 (by norm_num)) (imul_nx (-23241911/2000000000) (23241911/2000000000) pt76.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2411650569/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2346448603/10000000000) := imul_px (-2411650569/10000000000) (-2346448603/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (6792839/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (375701521/5000000000) := imul_nn (6792839/100000000) (375701521/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1947858357/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-213612863/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33495087161/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34361253041/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (241983321/5000000000) (448920481/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (37053940171/10000000000) (9583568231/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-31351457397/10000000000) (-30503831839/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (773306177/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8728282047/10000000000) := iadd (773306177/1250000000) (8728282047/10000000000) (iadd (37537906813/10000000000) (19616056943/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-54326987/250000000) (-295386537/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-7919195037/5000000000) (-15177461369/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (88306907/100000000) (4884119773/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3236142343/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2913076613/5000000000) := isub (3236142343/10000000000) (2913076613/5000000000) (isub (13004381889/10000000000) (7328421963/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (773306177/1250000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3236142343/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (69/128) (35/64) (357/320) (526193/2097152) (773306177/1250000000) (3236142343/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (357/320) ≤ t) (h4 : t ≤ (717/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (717/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (810825/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (814263/1048576) := imul_nn (810825/1048576) (814263/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1587/2048) (1719/1048576) (by norm_num) hx2
  have hc2 : (1426682851/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1789090847/2500000000) := cos_encl2 _ (1587/2048) (isub (1426682851/2000000000) (1789090847/2500000000) (imul_nn (357244201/500000000) (7144893623/10000000000) pt79.1 hd2.1 (by norm_num)) (imul_px (-2293953/2000000000) (2293953/2000000000) pt79.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (109136571/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7008176141/10000000000) := sin_encl2 _ (1587/2048) (iadd (109136571/156250000) (7008176141/10000000000) (imul_nn (6996453641/10000000000) (1749115761/2500000000) pt79.2 hd2.1 (by norm_num)) (imul_px (-11713097/10000000000) (11713097/10000000000) pt79.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2454671399/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (495188207/1000000000) := imul_nn (2454671399/5000000000) (495188207/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4807022901/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (96986863/200000000) := imul_nn (4807022901/10000000000) (96986863/200000000) hp2 hs2 (by norm_num)
  have hS2 : (7454671399/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1495188207/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4807022901/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (96986863/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (80299/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (80661/65536) := imul_nn (80299/65536) (80661/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2515/2048) (181/65536) (by norm_num) hx3
  have hc3 : (166746911/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693487301/5000000000) := cos_encl2 _ (2515/2048) (isub (166746911/500000000) (1693487301/5000000000) (imul_nn (3360950001/10000000000) (3360962821/10000000000) pt80.1 hd3.1 (by norm_num)) (imul_px (-26011781/10000000000) (26011781/10000000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4704478979/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (942755877/1000000000) := sin_encl2 _ (2515/2048) (iadd (4704478979/5000000000) (942755877/1000000000) (imul_nn (9418240403/10000000000) (376731053/400000000) pt80.2 hd3.1 (by norm_num)) (imul_px (-1856489/2000000000) (1856489/2000000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1844545947/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (23618451/125000000) := imul_nn (1844545947/10000000000) (23618451/125000000) hp3 hc3 (by norm_num)
  have hi3 : (5204070997/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (525930923/1000000000) := imul_nn (5204070997/10000000000) (525930923/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (3350777749/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (336827163/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5005546949/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (505432619/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (810825/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (814263/524288) := imul_nn (810825/524288) (814263/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1587/1024) (1719/524288) (by norm_num) hx4
  have hc4 : (177119747/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (242681077/10000000000) := cos_encl2 _ (1587/1024) (isub (177119747/10000000000) (242681077/10000000000) (imul_nn (209899847/10000000000) (209900977/10000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-327801/100000000) (327801/100000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9997054887/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998485047/10000000000) := sin_encl2 _ (1587/1024) (iadd (9997054887/10000000000) (9998485047/10000000000) (imul_nn (9997743097/10000000000) (9997796837/10000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-68821/1000000000) (68821/1000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (20972919/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (58098067/5000000000) := imul_nn (20972919/2500000000) (58098067/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2367521729/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4787292507/10000000000) := imul_nn (2367521729/5000000000) (4787292507/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16837780421/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4239388571/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3686534339/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14895944887/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (472673/262144) := imul_nn (470687/262144) (472673/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3685/2048) (993/262144) (by norm_num) hx5
  have hc5 : (-92090337/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2228451833/10000000000) := cos_encl2 _ (3685/2048) (isub (-92090337/400000000) (-2228451833/10000000000) (imul_py (-283170407/1250000000) (-1132673501/5000000000) pt82.1 hd5.1 (by norm_num)) (imul_px (-36895169/10000000000) (36895169/10000000000) pt82.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2432844027/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9748608357/10000000000) := sin_encl2 _ (3685/2048) (iadd (2432844027/2500000000) (9748608357/10000000000) (imul_nn (2434989323/2500000000) (9740027173/10000000000) pt82.2 hd5.1 (by norm_num)) (imul_nx (-134081/156250000) (134081/156250000) pt82.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-195819701/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-467933993/5000000000) := imul_px (-195819701/2000000000) (-467933993/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2043410413/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4145862933/10000000000) := imul_nn (2043410413/5000000000) (4145862933/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3964670479/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8010843149/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9416479091/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (952090391/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2095609/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2104839/1048576) := imul_nn (2095609/1048576) (2104839/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2051/1024) (4615/1048576) (by norm_num) hx6
  have hc6 : (-2114028137/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2074041623/5000000000) := cos_encl2 _ (2051/1024) (isub (-2114028137/5000000000) (-2074041623/5000000000) (imul_py (-2094045021/5000000000) (-2094024739/5000000000) pt83.1 hd6.1 (by norm_num)) (imul_px (-4995779/1250000000) (4995779/1250000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9062222859/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4549588057/5000000000) := sin_encl2 _ (2051/1024) (iadd (9062222859/10000000000) (4549588057/5000000000) (imul_nn (9080655511/10000000000) (4540371731/5000000000) pt83.2 hd6.1 (by norm_num)) (imul_nx (-4608163/2500000000) (4608163/2500000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1632104979/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-49342953/312500000) := imul_px (-1632104979/10000000000) (-49342953/312500000) hp6 hc6 (by norm_num)
  have hi6 : (3449549569/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (175622197/500000000) := imul_nn (3449549569/10000000000) (175622197/500000000) hp6 hs6 (by norm_num)
  have hS6 : (14226576937/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7221355901/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22282507751/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (281928147/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2275995/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2285925/1048576) := imul_nn (2275995/1048576) (2285925/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4455/2048) (4965/1048576) (by norm_num) hx7
  have hc7 : (-35765243/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-564445723/1000000000) := cos_encl2 _ (4455/2048) (isub (-35765243/62500000) (-564445723/1000000000) (imul_py (-710434989/1250000000) (-2841708099/5000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-4869871/1250000000) (4869871/1250000000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8200879369/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4127397041/5000000000) := sin_encl2 _ (4455/2048) (iadd (8200879369/10000000000) (4127397041/5000000000) (imul_nn (8227790607/10000000000) (2056970711/2500000000) pt84.2 hd7.1 (by norm_num)) (imul_nx (-13455619/5000000000) (13455619/5000000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-407054891/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-61789023/312500000) := imul_px (-407054891/2000000000) (-61789023/312500000) hp7 hc7 (by norm_num)
  have hi7 : (1436380657/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1467972999/5000000000) := imul_nn (1436380657/5000000000) (1467972999/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6095651241/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6232731533/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5031053813/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12745098879/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2432475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2442789/1048576) := imul_nn (2432475/1048576) (2442789/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4761/2048) (5157/1048576) (by norm_num) hx8
  have hc8 : (-1720200849/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6809013007/10000000000) := cos_encl2 _ (4761/2048) (isub (-1720200849/2500000000) (-6809013007/10000000000) (imul_py (-6844949593/10000000000) (-684486681/1000000000) pt85.1 hd8.1 (by norm_num)) (imul_px (-35853803/10000000000) (35853803/10000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (58051389/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1464768013/2000000000) := sin_encl2 _ (4761/2048) (iadd (58051389/80000000) (1464768013/2000000000) (imul_nn (7290087761/10000000000) (7290175929/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-4208017/1250000000) (4208017/1250000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-455934857/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2219535147/10000000000) := imul_px (-455934857/2000000000) (-2219535147/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2365377663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1213228231/5000000000) := imul_nn (2365377663/10000000000) (1213228231/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9911628197/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10245927919/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3440080841/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1395832711/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2570351/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2581393/1048576) := imul_nn (2570351/1048576) (2581393/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5031/2048) (5521/1048576) (by norm_num) hx9
  have hc9 : (-486074367/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-481903439/625000000) := cos_encl2 _ (5031/2048) (isub (-486074367/625000000) (-481903439/625000000) (imul_py (-7743876119/10000000000) (-7743768777/10000000000) pt86.1 hd9.1 (by norm_num)) (imul_px (-33313753/10000000000) (33313753/10000000000) pt86.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3143126919/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1591972053/2500000000) := sin_encl2 _ (5031/2048) (iadd (3143126919/5000000000) (1591972053/2500000000) (imul_nn (6327027173/10000000000) (6327114877/10000000000) pt86.2 hd9.1 (by norm_num)) (imul_nx (-8154667/2000000000) (8154667/2000000000) pt86.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2420368747/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-117937927/500000000) := imul_px (-2420368747/10000000000) (-117937927/500000000) hp9 hc9 (by norm_num)
  have hi9 : (48076783/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (990887317/5000000000) := imul_nn (48076783/250000000) (990887317/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (149825189/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7887169379/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (920116189/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14949214427/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (673401/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (676231/262144) := imul_nn (673401/262144) (676231/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (659/256) (1415/262144) (by norm_num) hx10
  have hc10 : (-8462160763/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4202010153/5000000000) := cos_encl2 _ (659/256) (isub (-8462160763/10000000000) (-4202010153/5000000000) (imul_py (-8433151963/10000000000) (-4216514553/5000000000) pt87.1 hd10.1 (by norm_num)) (imul_px (-36261/12500000) (36261/12500000) pt87.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5328594041/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2709856607/5000000000) := sin_encl2 _ (659/256) (iadd (5328594041/10000000000) (2709856607/5000000000) (imul_nn (5374114481/10000000000) (2687096387/5000000000) pt87.2 hd10.1 (by norm_num)) (imul_nx (-1138011/250000000) (1138011/250000000) pt87.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2490184081/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2428982561/10000000000) := imul_px (-2490184081/10000000000) (-2428982561/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (192512951/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1993593/12500000) := imul_nn (192512951/1250000000) (1993593/12500000) hp10 hs10 (by norm_num)
  have hS10 : (5001075369/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2729093409/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3872977707/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15746651627/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2804873/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2816887/1048576) := imul_nn (2804873/1048576) (2816887/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2745/1024) (6007/1048576) (by norm_num) hx11
  have hc11 : (-4490939429/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2232692869/2500000000) := cos_encl2 _ (2745/1024) (isub (-4490939429/5000000000) (-2232692869/2500000000) (imul_py (-8956398651/10000000000) (-8956251683/10000000000) pt88.1 hd11.1 (by norm_num)) (imul_px (-25480207/10000000000) (25480207/10000000000) pt88.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2198209059/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2249554267/5000000000) := sin_encl2 _ (2745/1024) (iadd (2198209059/5000000000) (2249554267/5000000000) (imul_nn (4447726833/10000000000) (4447799819/10000000000) pt88.2 hd11.1 (by norm_num)) (imul_nx (-10261743/2000000000) (10261743/2000000000) pt88.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-157039019/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1225978933/5000000000) := imul_px (-157039019/625000000) (-1225978933/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (15088047/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (39331169/312500000) := imul_nn (15088047/125000000) (39331169/312500000) hp11 hs11 (by norm_num)
  have hS11 : (497690213/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (375778619/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4023858177/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16375950331/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (1453217/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1459551/524288) := imul_nn (1453217/524288) (1459551/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5689/2048) (3167/524288) (by norm_num) hx12
  have hc12 : (-9367146219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9323992047/10000000000) := cos_encl2 _ (5689/2048) (isub (-9367146219/10000000000) (-9323992047/10000000000) (imul_py (-4672827193/5000000000) (-233637097/250000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-21491833/10000000000) (21491833/10000000000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (218837179/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (722873199/2000000000) := sin_encl2 _ (5689/2048) (iadd (218837179/625000000) (722873199/2000000000) (imul_nn (3557847973/10000000000) (1778956443/5000000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-56453109/10000000000) (56453109/10000000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-125101493/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1221308857/5000000000) := imul_px (-125101493/500000000) (-1221308857/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (917264737/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (965422279/10000000000) := imul_nn (917264737/10000000000) (965422279/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2715759/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (281805619/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33108130153/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33717322941/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13 : (1500261/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1506715/524288) := imul_nn (1500261/524288) (1506715/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5873/2048) (3227/524288) (by norm_num) hx13
  have hc13 : (-1205479639/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610355589/10000000000) := cos_encl2 _ (5873/2048) (isub (-1205479639/1250000000) (-9610355589/10000000000) (imul_py (-9627187531/10000000000) (-962700517/1000000000) pt90.1 hd13.1 (by norm_num)) (imul_px (-16649581/10000000000) (16649581/10000000000) pt90.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (264573677/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2764298961/10000000000) := sin_encl2 _ (5873/2048) (iadd (264573677/1000000000) (2764298961/10000000000) (imul_nn (540998449/2000000000) (1352521743/5000000000) pt90.2 hd13.1 (by norm_num)) (imul_nx (-2370219/400000000) (2370219/400000000) pt90.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2468696821/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2411315837/10000000000) := imul_px (-2468696821/10000000000) (-2411315837/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (165959181/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (707624567/10000000000) := imul_nn (165959181/2500000000) (707624567/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-77571113/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1847704599/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33771966877/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8606236877/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (425838169/5000000000) (232713339/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (37676850547/10000000000) (19283349503/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-32093058673/10000000000) (-31347105881/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1608867053/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (419157991/500000000) := iadd (1608867053/2500000000) (419157991/500000000) (iadd (7705705377/2000000000) (39730265701/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1390462201/5000000000) (-2061345443/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3227338829/2000000000) (-7783382991/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (2157469353/2500000000) (9199119371/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3586722209/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (544547129/1000000000) := isub (3586722209/10000000000) (544547129/1000000000) (isub (639292079/500000000) (7037674351/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1608867053/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3586722209/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (17/32) (69/128) (717/640) (4294749/16777216) (1608867053/2500000000) (3586722209/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (717/640) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (717/640) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (407131/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408997/524288) := imul_nn (407131/524288) (408997/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (797/1024) (933/524288) (by norm_num) hx2
  have hc2 : (355421649/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7133432229/10000000000) := cos_encl2 _ (797/1024) (isub (355421649/500000000) (7133432229/10000000000) (imul_nn (3560463483/5000000000) (7120938243/10000000000) pt93.1 hd2.1 (by norm_num)) (imul_px (-6246993/5000000000) (6246993/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3504079961/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3516757631/5000000000) := sin_encl2 _ (797/1024) (iadd (3504079961/5000000000) (3516757631/5000000000) (imul_nn (7020832033/10000000000) (7020843151/10000000000) pt93.2 hd2.1 (by norm_num)) (imul_px (-12672111/10000000000) (12672111/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (30575939/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4936014737/10000000000) := imul_nn (30575939/62500000) (4936014737/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2411570267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1216719171/2500000000) := imul_nn (2411570267/5000000000) (1216719171/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (93075939/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14936014737/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2411570267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1216719171/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1290575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296049/1048576) := imul_nn (1290575/1048576) (1296049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1263/1024) (2737/1048576) (by norm_num) hx3
  have hc3 : (3285686449/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3334958551/10000000000) := cos_encl2 _ (1263/1024) (isub (3285686449/10000000000) (3334958551/10000000000) (imul_nn (3310316861/10000000000) (3310328139/10000000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-6157603/2500000000) (6157603/2500000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2356879911/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9444833073/10000000000) := sin_encl2 _ (1263/1024) (iadd (2356879911/2500000000) (9444833073/10000000000) (imul_nn (1887232057/2000000000) (589762027/625000000) pt94.2 hd3.1 (by norm_num)) (imul_px (-8640641/10000000000) (8640641/10000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (454326229/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1860458123/10000000000) := imul_nn (454326229/2500000000) (1860458123/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2607168709/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2634472983/5000000000) := imul_nn (2607168709/5000000000) (2634472983/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4177363789/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (839823643/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (156835593/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (202716453/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (407037/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (407037/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3187/2048) (899/262144) (by norm_num) hx4
  have hc4 : (56071641/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (180725049/10000000000) := cos_encl2 _ (3187/2048) (isub (56071641/5000000000) (180725049/10000000000) (imul_nn (73216867/5000000000) (146434597/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-8572613/2500000000) (8572613/2500000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998366803/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9999429973/10000000000) := sin_encl2 _ (3187/2048) (iadd (9998366803/10000000000) (9999429973/10000000000) (imul_nn (2499717247/2500000000) (2499731947/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-100437/2000000000) (100437/2000000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (26557987/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (86531477/10000000000) := imul_nn (26557987/5000000000) (86531477/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4735664839/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (239387247/500000000) := imul_nn (4735664839/10000000000) (239387247/500000000) hp4 hs4 (by norm_num)
  have hS4 : (1676257113/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16883004337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14773142791/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1492356759/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1890229/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1890229/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (925/512) (4171/1048576) (by norm_num) hx5
  have hc5 : (-2375316551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1148972427/5000000000) := cos_encl2 _ (925/512) (isub (-2375316551/10000000000) (-1148972427/5000000000) (imul_py (-1168319973/5000000000) (-2336621459/10000000000) pt96.1 hd5.1 (by norm_num)) (imul_px (-7735321/2000000000) (7735321/2000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1214225313/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9732468689/10000000000) := sin_encl2 _ (925/512) (iadd (1214225313/1250000000) (9732468689/10000000000) (imul_nn (4861548567/5000000000) (9723174059/10000000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-929463/1000000000) (929463/1000000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-252542119/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-120631563/1250000000) := imul_px (-252542119/2500000000) (-120631563/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4079440557/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (517374887/1250000000) := imul_nn (4079440557/10000000000) (517374887/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (7876201327/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15917951833/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4713145837/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9531283343/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1052419/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1057021/524288) := imul_nn (1052419/524288) (1057021/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (515/256) (2301/524288) (by norm_num) hx6
  have hc6 : (-4307429041/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-422800681/1000000000) := cos_encl2 _ (515/256) (isub (-4307429041/10000000000) (-422800681/1000000000) (imul_py (-4267738477/10000000000) (-2133848687/5000000000) pt97.1 hd6.1 (by norm_num)) (imul_px (-9922641/2500000000) (9922641/2500000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9024766431/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (906231411/1000000000) := sin_encl2 _ (515/256) (iadd (9024766431/10000000000) (906231411/1000000000) (imul_nn (9043496721/10000000000) (452179191/500000000) pt97.2 hd6.1 (by norm_num)) (imul_nx (-1873029/1000000000) (1873029/1000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-41568607/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-201174691/1250000000) := imul_px (-41568607/250000000) (-201174691/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (85882293/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3498214551/10000000000) := imul_nn (85882293/250000000) (3498214551/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7044829187/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2861710861/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5571968767/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22560781237/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1142943/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1147745/524288) := imul_nn (1142943/524288) (1147745/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2237/1024) (2401/524288) (by norm_num) hx7
  have hc7 : (-1449250999/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5722069867/10000000000) := cos_encl2 _ (2237/1024) (isub (-1449250999/2500000000) (-5722069867/10000000000) (imul_py (-575956713/1000000000) (-5759506733/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-18718433/5000000000) (18718433/5000000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1018542501/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1640235623/2000000000) := sin_encl2 _ (2237/1024) (iadd (1018542501/1250000000) (1640235623/2000000000) (imul_nn (40873581/50000000) (8174801923/10000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-25758/9765625) (25758/9765625) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2061794699/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2004436379/10000000000) := imul_px (-2061794699/10000000000) (-2004436379/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2854356819/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (583375329/2000000000) := imul_nn (2854356819/10000000000) (583375329/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (481114547/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6152058963/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25142231887/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12738828941/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1221367/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1221367/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4781/2048) (2569/524288) (by norm_num) hx8
  have hc8 : (-1390241533/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3440169851/5000000000) := cos_encl2 _ (4781/2048) (isub (-1390241533/2000000000) (-3440169851/5000000000) (imul_py (-1728953799/2500000000) (-6915732171/10000000000) pt99.1 hd8.1 (by norm_num)) (imul_px (-35392469/10000000000) (35392469/10000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7189010101/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1814217877/2500000000) := sin_encl2 _ (4781/2048) (iadd (7189010101/10000000000) (1814217877/2500000000) (imul_nn (902862181/1250000000) (7222984161/10000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-33887347/10000000000) (33887347/10000000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-18423999/80000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1121392761/5000000000) := imul_px (-18423999/80000000) (-1121392761/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (468680573/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (480853831/2000000000) := imul_nn (468680573/2000000000) (480853831/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (48624319/50000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2515333101/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (429463043/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27881927037/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2581151/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2592097/1048576) := imul_nn (2581151/1048576) (2592097/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1263/512) (5473/1048576) (by norm_num) hx9
  have hc9 : (-980119183/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-388781561/500000000) := cos_encl2 _ (1263/512) (isub (-980119183/1250000000) (-388781561/500000000) (imul_py (-7808345523/10000000000) (-7808239161/10000000000) pt100.1 hd9.1 (by norm_num)) (imul_px (-32607941/10000000000) (32607941/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (387908639/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6288134011/10000000000) := sin_encl2 _ (1263/512) (iadd (387908639/625000000) (6288134011/10000000000) (imul_nn (48806981/78125000) (6247378667/10000000000) pt100.2 hd9.1 (by norm_num)) (imul_nx (-2547209/625000000) (2547209/625000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-305026607/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-29733713/125000000) := imul_px (-305026607/1250000000) (-29733713/125000000) hp9 hc9 (by norm_num)
  have hi9 : (949342483/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1956954027/10000000000) := imul_nn (949342483/5000000000) (1956954027/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (113822671/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1920658841/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14692159859/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3729860133/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (169051/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (169051/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2647/1024) (357/65536) (by norm_num) hx10
  have hc10 : (-340767001/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8461488749/10000000000) := cos_encl2 _ (2647/1024) (isub (-340767001/400000000) (-8461488749/10000000000) (imul_py (-4245197437/5000000000) (-84902689/100000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-28780151/10000000000) (28780151/10000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236965081/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5329544417/10000000000) := sin_encl2 _ (2647/1024) (iadd (5236965081/10000000000) (5329544417/10000000000) (imul_nn (2641607777/5000000000) (660411743/1250000000) pt101.2 hd10.1 (by norm_num)) (imul_nx (-46250473/10000000000) (46250473/10000000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-250696183/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-48911849/200000000) := imul_px (-250696183/1000000000) (-48911849/200000000) hp10 hc10 (by norm_num)
  have hi10 : (1513620433/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (392085043/2500000000) := imul_nn (1513620433/10000000000) (392085043/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2388844557/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2618521457/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30897940151/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7851805309/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2816639/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2828673/1048576) := imul_nn (2816639/1048576) (2828673/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5513/2048) (6017/1048576) (by norm_num) hx11
  have hc11 : (-2257681881/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8980691559/10000000000) := cos_encl2 _ (5513/2048) (isub (-2257681881/2500000000) (-8980691559/10000000000) (imul_py (-9005783677/10000000000) (-4502817703/5000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-24943847/10000000000) (24943847/10000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1073796953/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4398614409/10000000000) := sin_encl2 _ (5513/2048) (iadd (1073796953/2500000000) (4398614409/10000000000) (imul_nn (2173432663/5000000000) (869387379/2000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-25838757/5000000000) (25838757/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-631572353/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1232831753/5000000000) := imul_px (-631572353/2500000000) (-1232831753/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (235850163/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1230484807/10000000000) := imul_nn (235850163/2000000000) (1230484807/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1125699851/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (173211213/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16038595483/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32637706043/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12 : (729699/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (729699/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5713/2048) (1565/262144) (by norm_num) hx12
  have hc12 : (-4703645743/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9365953269/10000000000) := cos_encl2 _ (5713/2048) (isub (-4703645743/5000000000) (-9365953269/10000000000) (imul_py (-293334563/312500000) (-9386538739/10000000000) pt103.1 hd12.1 (by norm_num)) (imul_px (-2058547/1000000000) (2058547/1000000000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3392051609/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (219011897/625000000) := sin_encl2 _ (5713/2048) (iadd (3392051609/10000000000) (219011897/625000000) (imul_nn (215505641/625000000) (689630341/2000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-56038647/10000000000) (56038647/10000000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-125637647/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2453610347/10000000000) := imul_px (-125637647/500000000) (-2453610347/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (17772399/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (935993599/10000000000) := imul_nn (17772399/200000000) (935993599/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-130676619/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (317769061/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8241452729/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16786849821/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13 : (1506395/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1506395/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5897/2048) (3237/524288) (by norm_num) hx13
  have hc13 : (-2418557247/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4821018959/5000000000) := cos_encl2 _ (5897/2048) (isub (-2418557247/2500000000) (-4821018959/5000000000) (imul_py (-1931645099/2000000000) (-9658041411/10000000000) pt104.1 hd13.1 (by norm_num)) (imul_px (-16003493/10000000000) (16003493/10000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532361591/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (331459057/1250000000) := sin_encl2 _ (5897/2048) (iadd (2532361591/10000000000) (331459057/1250000000) (imul_nn (2591992321/10000000000) (1296020863/5000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-5963073/1000000000) (5963073/1000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1238238373/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-241926519/1000000000) := imul_px (-1238238373/5000000000) (-241926519/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (79423747/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (678793647/10000000000) := imul_nn (79423747/1250000000) (678793647/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-85557187/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2101496129/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8400300223/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34252493289/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (968658371/10000000000) (256671561/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (18821922687/5000000000) (38534054951/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-16097098849/5000000000) (-3145044747/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6418306047/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4183482643/5000000000) := iadd (6418306047/10000000000) (4183482643/5000000000) (iadd (7722500749/2000000000) (9954353189/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-770014683/2500000000) (-1177166191/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1605585623/1000000000) (-484001673/312500000) hM hI13 (by norm_num)
  have f3 := icmul (1032508711/1250000000) (8824317411/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3583677393/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (68018177/125000000) := isub (3583677393/10000000000) (68018177/125000000) (isub (3101998701/2500000000) (1712690481/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6418306047/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3583677393/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (17/32) (69/128) (9/8) (4294749/16777216) (6418306047/10000000000) (3583677393/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (357/320) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (357/320) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2 : (405245/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/524288) := imul_nn (405245/524288) (408835/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (795/1024) (1795/524288) (by norm_num) hx2
  have hc2 : (3555302943/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (715862677/1000000000) := cos_encl2 _ (795/1024) (isub (3555302943/5000000000) (715862677/1000000000) (imul_nn (356729771/500000000) (1783659309/2500000000) pt105.1 hd2.1 (by norm_num)) (imul_px (-11994767/5000000000) (11994767/5000000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3491226913/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3515674239/5000000000) := sin_encl2 _ (795/1024) (iadd (3491226913/5000000000) (3515674239/5000000000) (imul_nn (3503440309/5000000000) (3503460843/5000000000) pt105.2 hd2.1 (by norm_num)) (imul_px (-3053349/1250000000) (3053349/1250000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (608402151/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (985339327/2000000000) := imul_nn (608402151/1250000000) (985339327/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1194874247/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (151221919/312500000) := imul_nn (1194874247/2500000000) (151221919/312500000) hp2 hs2 (by norm_num)
  have hS2 : (1858402151/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2985339327/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1194874247/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (151221919/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1285175/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296329/1048576) := imul_nn (1285175/1048576) (1296329/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2521/2048) (5577/1048576) (by norm_num) hx3
  have hc3 : (3283164089/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3383500423/10000000000) := cos_encl2 _ (2521/2048) (isub (3283164089/10000000000) (3383500423/10000000000) (imul_nn (1666654341/5000000000) (333335583/1000000000) pt106.1 hd3.1 (by norm_num)) (imul_px (-50144593/10000000000) (50144593/10000000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1882044037/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9445811389/10000000000) := sin_encl2 _ (2521/2048) (iadd (1882044037/2000000000) (9445811389/10000000000) (imul_nn (9427949111/10000000000) (9428082463/10000000000) pt106.2 hd3.1 (by norm_num)) (imul_px (-8864463/5000000000) (8864463/5000000000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (225048857/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (467851647/2500000000) := imul_nn (225048857/1250000000) (467851647/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5160288647/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5224457353/10000000000) := imul_nn (5160288647/10000000000) (5224457353/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16276961/9765625) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16798103223/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1987957127/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10063558761/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4 : (1621711/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1635633/1048576) := imul_nn (1621711/1048576) (1635633/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3181/2048) (6961/1048576) (by norm_num) hx4
  have hc4 : (3417149/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6052567/250000000) := cos_encl2 _ (3181/2048) (isub (3417149/312500000) (6052567/250000000) (imul_nn (175723787/10000000000) (175727661/10000000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-66375019/10000000000) (66375019/10000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (499853449/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499905611/2500000000) := sin_encl2 _ (3181/2048) (iadd (499853449/500000000) (2499905611/2500000000) (imul_nn (9998235553/10000000000) (9998455871/10000000000) pt107.2 hd4.1 (by norm_num)) (imul_px (-1166573/10000000000) (1166573/10000000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (25617231/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28667629/2500000000) := imul_nn (25617231/5000000000) (28667629/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1171011027/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4736262547/10000000000) := imul_nn (1171011027/2500000000) (4736262547/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8359421263/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16912773739/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14623829743/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3699955327/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5 : (470687/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (474721/262144) := imul_nn (470687/262144) (474721/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3693/2048) (2017/262144) (by norm_num) hx5
  have hc5 : (-594566587/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1114225591/5000000000) := cos_encl2 _ (3693/2048) (isub (-594566587/2500000000) (-1114225591/5000000000) (imul_py (-2303392857/10000000000) (-2303324673/10000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-74873491/10000000000) (74873491/10000000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9713092893/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4874413339/5000000000) := sin_encl2 _ (3693/2048) (iadd (9713092893/10000000000) (4874413339/5000000000) (imul_nn (9730815761/10000000000) (973110381/1000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-4430717/2500000000) (4430717/2500000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-499392647/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-924173973/10000000000) := imul_px (-499392647/5000000000) (-924173973/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4028173347/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4094152331/10000000000) := imul_nn (4028173347/10000000000) (4094152331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (982503577/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7994299883/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1865200309/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18893973639/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (1048009/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1056823/524288) := imul_nn (1048009/524288) (1056823/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4111/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-4304129517/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-830326257/2000000000) := cos_encl2 _ (4111/2048) (isub (-4304129517/10000000000) (-830326257/2000000000) (imul_py (-1056988771/2500000000) (-2113902859/5000000000) pt109.1 hd6.1 (by norm_num)) (imul_px (-76174433/10000000000) (76174433/10000000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9026392133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4548895003/5000000000) := sin_encl2 _ (4111/2048) (iadd (9026392133/10000000000) (4548895003/5000000000) (imul_nn (4530965497/5000000000) (1812450229/2000000000) pt109.2 hd6.1 (by norm_num)) (imul_nx (-35538861/10000000000) (35538861/10000000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1638375041/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-779178803/5000000000) := imul_px (-1638375041/10000000000) (-779178803/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3388149349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (865772743/2500000000) := imul_nn (3388149349/10000000000) (865772743/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (14081682191/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (180378027/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22040152439/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22357064611/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (2276359/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2295801/1048576) := imul_nn (2276359/1048576) (2295801/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4465/2048) (9721/1048576) (by norm_num) hx7
  have hc7 : (-5799606999/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2823660731/5000000000) := cos_encl2 _ (4465/2048) (isub (-5799606999/10000000000) (-2823660731/5000000000) (imul_py (-572358721/1000000000) (-5723341251/10000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-76019789/10000000000) (76019789/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (31822733/39062500) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8253094981/10000000000) := sin_encl2 _ (4465/2048) (iadd (31822733/39062500) (8253094981/10000000000) (imul_nn (65597449/80000000) (256251047/312500000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-53061477/10000000000) (53061477/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1015799651/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-389681101/2000000000) := imul_px (-1015799651/5000000000) (-389681101/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2810698607/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2891054861/10000000000) := imul_nn (2810698607/10000000000) (2891054861/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12050082889/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2496367331/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12425425523/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1578007467/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8 : (1216247/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1226505/524288) := imul_nn (1216247/524288) (1226505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4771/2048) (5129/524288) (by norm_num) hx8
  have hc8 : (-695145487/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-85114309/125000000) := cos_encl2 _ (4771/2048) (isub (-695145487/1000000000) (-85114309/125000000) (imul_py (-215014513/312500000) (-3440067587/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_px (-35495227/5000000000) (35495227/5000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (179725229/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3661988349/5000000000) := sin_encl2 _ (4771/2048) (iadd (179725229/250000000) (3661988349/5000000000) (imul_nn (7256319307/10000000000) (7256666551/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-67310147/10000000000) (67310147/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1132984509/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1091905373/5000000000) := imul_px (-1132984509/5000000000) (-1091905373/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2305639857/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1193700067/5000000000) := imul_nn (2305639857/10000000000) (1193700067/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (9784113871/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10298025909/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27156490903/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13817759803/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (160627/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (161997/65536) := imul_nn (160627/65536) (161997/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5041/2048) (685/65536) (by norm_num) hx9
  have hc9 : (-1960103627/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1541703279/2000000000) := cos_encl2 _ (5041/2048) (isub (-1960103627/2500000000) (-1541703279/2000000000) (imul_py (-3887338899/5000000000) (-1554850621/2000000000) pt112.1 hd9.1 (by norm_num)) (imul_px (-6573671/1000000000) (6573671/1000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6207621121/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6370490743/10000000000) := sin_encl2 _ (5041/2048) (iadd (6207621121/10000000000) (6370490743/10000000000) (imul_nn (6288884157/10000000000) (6289227707/10000000000) pt112.2 hd9.1 (by norm_num)) (imul_nx (-20315759/2500000000) (20315759/2500000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-29981471/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1159015447/5000000000) := imul_px (-29981471/125000000) (-1159015447/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (933348053/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1948842713/10000000000) := imul_nn (933348053/5000000000) (1948842713/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7385596191/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1595999003/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29023187009/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29584362319/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10 : (168347/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (169765/65536) := imul_nn (168347/65536) (169765/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5283/2048) (709/65536) (by norm_num) hx10
  have hc10 : (-8519545219/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8403750543/10000000000) := cos_encl2 _ (5283/2048) (isub (-8519545219/10000000000) (-8403750543/10000000000) (imul_py (-2115473869/2500000000) (-4230700143/5000000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-57649743/10000000000) (57649743/10000000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5236963521/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355091271/2500000000) := sin_encl2 _ (5283/2048) (iadd (5236963521/10000000000) (1355091271/2500000000) (imul_nn (5328508381/10000000000) (5203926/9765625) pt113.2 hd10.1 (by norm_num)) (imul_nx (-4577243/500000000) (4577243/500000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1231187417/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-477120313/2000000000) := imul_px (-1231187417/5000000000) (-477120313/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1486634843/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (783314733/5000000000) := imul_nn (1486634843/10000000000) (783314733/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4923221357/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (111887869/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7627455463/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6230198357/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11 : (701275/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (707237/262144) := imul_nn (701275/262144) (707237/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2751/1024) (2981/262144) (by norm_num) hx11
  have hc11 : (-70564743/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8931744291/10000000000) := cos_encl2 _ (2751/1024) (isub (-70564743/78125000) (-8931744291/10000000000) (imul_py (-4491153041/5000000000) (-8981725313/10000000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-24990511/5000000000) (24990511/5000000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (214640869/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2248694087/5000000000) := sin_encl2 _ (2751/1024) (iadd (214640869/500000000) (2248694087/5000000000) (imul_nn (878992137/2000000000) (4395244869/10000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-20428661/2000000000) (20428661/2000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-15498949/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-601678353/2500000000) := imul_px (-15498949/62500000) (-601678353/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (231345207/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (246953319/2000000000) := imul_nn (231345207/2000000000) (246953319/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2443389517/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1593840019/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31666547887/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1619287919/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12 : (726627/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (732829/262144) := imul_nn (726627/262144) (732829/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5701/2048) (3101/262144) (by norm_num) hx12
  have hc12 : (-293993137/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9324246249/10000000000) := cos_encl2 _ (5701/2048) (isub (-293993137/312500000) (-9324246249/10000000000) (imul_py (-1873268197/2000000000) (-585355353/625000000) pt115.1 hd12.1 (by norm_num)) (imul_px (-41439399/10000000000) (41439399/10000000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (678409871/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1806945201/5000000000) := sin_encl2 _ (5701/2048) (iadd (678409871/2000000000) (1806945201/5000000000) (imul_nn (3502847327/10000000000) (350309243/1000000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-27699493/2500000000) (27699493/2500000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2464570653/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2395720767/10000000000) := imul_px (-2464570653/10000000000) (-2395720767/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (108941823/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (94673641/1000000000) := imul_nn (108941823/1250000000) (94673641/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1323821/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (791959271/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32538082471/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3333249479/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13 : (1500251/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1512869/524288) := imul_nn (1500251/524288) (1512869/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5885/2048) (6309/524288) (by norm_num) hx13
  have hc13 : (-9674743729/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9610302191/10000000000) := cos_encl2 _ (5885/2048) (isub (-9674743729/10000000000) (-9610302191/10000000000) (imul_py (-9642872043/10000000000) (-9642173877/10000000000) pt116.1 hd13.1 (by norm_num)) (imul_px (-15935843/5000000000) (15935843/5000000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2532359167/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (691156303/2500000000) := sin_encl2 _ (5885/2048) (iadd (2532359167/10000000000) (691156303/2500000000) (imul_nn (2648396307/10000000000) (331073509/1250000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-5801857/500000000) (5801857/500000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1213737113/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2363464063/10000000000) := imul_px (-1213737113/5000000000) (-2363464063/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (311391867/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (693667619/10000000000) := imul_nn (311391867/5000000000) (693667619/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1224327681/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-196438099/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6632173241/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34026162409/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp118 rp119 h1 h2
  have hx14 : (3087161/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3113159/1048576) := imul_nn (3087161/1048576) (3113159/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6055/2048) (12999/1048576) (by norm_num) hx14
  have hc14 : (-4926040331/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9805706253/10000000000) := cos_encl2 _ (6055/2048) (isub (-4926040331/5000000000) (-9805706253/10000000000) (imul_py (-9829271101/10000000000) (-4914257907/5000000000) pt117.1 hd14.1 (by norm_num)) (imul_px (-22809561/10000000000) (22809561/10000000000) pt117.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1717960689/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (392361067/2000000000) := sin_encl2 _ (6055/2048) (iadd (1717960689/10000000000) (392361067/2000000000) (imul_nn (11498827/62500000) (229994213/1250000000) pt117.2 hd14.1 (by norm_num)) (imul_nx (-121851631/10000000000) (121851631/10000000000) pt117.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2375164133/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2315739943/10000000000) := imul_px (-2375164133/10000000000) (-2315739943/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (405717863/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (94591383/2000000000) := imul_nn (405717863/10000000000) (94591383/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-964763899/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-777448947/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8391646017/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8624779831/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp121 rp122 h1 h2
  have hx15 : (3167565/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3194547/1048576) := imul_nn (3167565/1048576) (3194547/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6213/2048) (13491/1048576) (by norm_num) hx15
  have hc15 : (-9955698737/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9927164529/10000000000) := cos_encl2 _ (6213/2048) (isub (-9955698737/10000000000) (-9927164529/10000000000) (imul_py (-9941843063/10000000000) (-9941020203/10000000000) pt120.1 hd15.1 (by norm_num)) (imul_px (-6927837/5000000000) (6927837/5000000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (948918837/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (30120797/250000000) := sin_encl2 _ (6213/2048) (iadd (948918837/10000000000) (30120797/250000000) (imul_nn (1076830791/10000000000) (538459963/5000000000) pt120.2 hd15.1 (by norm_num)) (imul_nx (-63955977/5000000000) (63955977/5000000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-578129839/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2257615957/10000000000) := imul_px (-578129839/2500000000) (-2257615957/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (215801229/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (139929759/5000000000) := imul_nn (215801229/10000000000) (139929759/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7136338851/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1536215173/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33782385297/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17389489421/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (2784390001/10000000000) (328940619/1000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (9422118399/2500000000) (19563175599/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1734389517/500000000) (-6772847871/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (5785073257/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8551518033/10000000000) := iadd (5785073257/10000000000) (8551518033/10000000000) (iadd (40472863597/10000000000) (10603939347/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1003547651/1250000000) (-6855360209/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-400773389/250000000) (-15307643337/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (647403687/2000000000) (419789277/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3081369359/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1484639229/2500000000) := isub (3081369359/10000000000) (1484639229/2500000000) (isub (7279262129/10000000000) (9175575351/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5785073257/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3081369359/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (69/128) (35/64) (9/8) (974257/4194304) (5785073257/10000000000) (3081369359/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (177/160) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  rcases le_total t (357/320) with g1 | g1
  · 
    rcases le_total σ (69/128) with g2 | g2
    · 
      rcases le_total t (711/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (69/128) with g4 | g4
    · 
      rcases le_total t (717/640) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (35/64) → (177/160) ≤ |s.im| → |s.im| ≤ (9/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c55
end EM

#print axioms EM.RB_T120_c55.zeta_ne_zero_rect
