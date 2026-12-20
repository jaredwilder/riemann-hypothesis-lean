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

namespace RB_T120_c57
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

theorem pt0 : ((7445358461/10000000000) ≤ Real.cos (1497/2048) ∧ Real.cos (1497/2048) ≤ (3722679231/5000000000)) ∧ ((3337912423/5000000000) ≤ Real.sin (1497/2048) ∧ Real.sin (1497/2048) ≤ (6675824847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4005389099/10000000000) ≤ Real.cos (2373/2048) ∧ Real.cos (2373/2048) ≤ (40053891/100000000)) ∧ ((9162797507/10000000000) ≤ Real.sin (2373/2048) ∧ Real.sin (2373/2048) ≤ (2290699377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((543336261/5000000000) ≤ Real.cos (1497/1024) ∧ Real.cos (1497/1024) ≤ (1086672523/10000000000)) ∧ ((9940781801/10000000000) ≤ Real.sin (1497/1024) ∧ Real.sin (1497/1024) ≤ (4970390901/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-630662163/5000000000) ≤ Real.cos (869/512) ∧ Real.cos (869/512) ≤ (-50452973/400000000)) ∧ ((9920134119/10000000000) ≤ Real.sin (869/512) ∧ Real.sin (869/512) ≤ (248003353/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3699774667/5000000000) ≤ Real.cos (1511/2048) ∧ Real.cos (1511/2048) ≤ (1479909867/2000000000)) ∧ ((269062579/400000000) ≤ Real.sin (1511/2048) ∧ Real.sin (1511/2048) ≤ (1681641119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((244451607/625000000) ≤ Real.cos (1197/1024) ∧ Real.cos (1197/1024) ≤ (3911225713/10000000000)) ∧ ((1150423247/1250000000) ≤ Real.sin (1197/1024) ∧ Real.sin (1197/1024) ≤ (9203385977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((191105331/2000000000) ≤ Real.cos (3021/2048) ∧ Real.cos (3021/2048) ≤ (1866263/19531250)) ∧ ((4977121879/5000000000) ≤ Real.sin (3021/2048) ∧ Real.sin (3021/2048) ≤ (9954243759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-1648293077/5000000000) ≤ Real.cos (3905/2048) ∧ Real.cos (3905/2048) ≤ (-3296586153/10000000000)) ∧ ((9441002051/10000000000) ≤ Real.sin (3905/2048) ∧ Real.sin (3905/2048) ≤ (2360250513/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((3711248627/5000000000) ≤ Real.cos (47/64) ∧ Real.cos (47/64) ≤ (1484499451/2000000000)) ∧ ((1675308451/2500000000) ≤ Real.sin (47/64) ∧ Real.sin (47/64) ≤ (1340246761/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((989029329/2500000000) ≤ Real.cos (149/128) ∧ Real.cos (149/128) ≤ (3956117317/10000000000)) ∧ ((9184178557/10000000000) ≤ Real.sin (149/128) ∧ Real.sin (149/128) ≤ (4592089279/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((509346549/5000000000) ≤ Real.cos (47/32) ∧ Real.cos (47/32) ≤ (1018693099/10000000000)) ∧ ((9947977903/10000000000) ≤ Real.sin (47/32) ∧ Real.sin (47/32) ≤ (621748619/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((-1338786093/10000000000) ≤ Real.cos (873/512) ∧ Real.cos (873/512) ≤ (-334696523/2500000000)) ∧ ((4954988693/5000000000) ≤ Real.sin (873/512) ∧ Real.sin (873/512) ≤ (9909977387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((-160674117/500000000) ≤ Real.cos (3887/2048) ∧ Real.cos (3887/2048) ≤ (-3213482339/10000000000)) ∧ ((4734805467/5000000000) ≤ Real.sin (3887/2048) ∧ Real.sin (3887/2048) ≤ (1893922187/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((1839175657/2500000000) ≤ Real.cos (381/512) ∧ Real.cos (381/512) ≤ (7356702629/10000000000)) ∧ ((169334961/250000000) ≤ Real.sin (381/512) ∧ Real.sin (381/512) ≤ (6773398441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((3816651093/10000000000) ≤ Real.cos (2415/2048) ∧ Real.cos (2415/2048) ≤ (1908325547/5000000000)) ∧ ((1848601357/2000000000) ≤ Real.sin (2415/2048) ∧ Real.sin (2415/2048) ≤ (4621503393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((412107357/5000000000) ≤ Real.cos (381/256) ∧ Real.cos (381/256) ≤ (164842943/2000000000)) ∧ ((4982987811/5000000000) ≤ Real.sin (381/256) ∧ Real.sin (381/256) ≤ (9965975623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-156101707/1000000000) ≤ Real.cos (1769/1024) ∧ Real.cos (1769/1024) ≤ (-1561017069/10000000000)) ∧ ((2469352467/2500000000) ≤ Real.sin (1769/1024) ∧ Real.sin (1769/1024) ≤ (9877409869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-1726430031/5000000000) ≤ Real.cos (3939/2048) ∧ Real.cos (3939/2048) ≤ (-3452860061/10000000000)) ∧ ((9384975087/10000000000) ≤ Real.sin (3939/2048) ∧ Real.sin (3939/2048) ≤ (586560943/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((3656779751/5000000000) ≤ Real.cos (1537/2048) ∧ Real.cos (1537/2048) ≤ (7313559503/10000000000)) ∧ ((6819959487/10000000000) ≤ Real.sin (1537/2048) ∧ Real.sin (1537/2048) ≤ (106561867/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((232604699/625000000) ≤ Real.cos (609/512) ∧ Real.cos (609/512) ≤ (744335037/2000000000)) ∧ ((9281655769/10000000000) ≤ Real.sin (609/512) ∧ Real.sin (609/512) ≤ (928165577/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((348815259/5000000000) ≤ Real.cos (1537/1024) ∧ Real.cos (1537/1024) ≤ (697630519/10000000000)) ∧ ((4987817951/5000000000) ≤ Real.sin (1537/1024) ∧ Real.sin (1537/1024) ≤ (9975635903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-1710344109/10000000000) ≤ Real.cos (3569/2048) ∧ Real.cos (3569/2048) ≤ (-427586027/2500000000)) ∧ ((4926325279/5000000000) ≤ Real.sin (3569/2048) ∧ Real.sin (3569/2048) ≤ (9852650559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-1804091171/5000000000) ≤ Real.cos (3973/2048) ∧ Real.cos (3973/2048) ≤ (-3608182341/10000000000)) ∧ ((9326361573/10000000000) ≤ Real.sin (3973/2048) ∧ Real.sin (3973/2048) ≤ (4663180787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((1467365429/2000000000) ≤ Real.cos (765/1024) ∧ Real.cos (765/1024) ≤ (3668413573/5000000000)) ∧ ((339746109/500000000) ≤ Real.sin (765/1024) ∧ Real.sin (765/1024) ≤ (6794922181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((3766951223/10000000000) ≤ Real.cos (1213/1024) ∧ Real.cos (1213/1024) ≤ (470868903/1250000000)) ∧ ((9263372953/10000000000) ≤ Real.sin (1213/1024) ∧ Real.sin (1213/1024) ≤ (4631686477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((380468973/5000000000) ≤ Real.cos (3061/2048) ∧ Real.cos (3061/2048) ≤ (760937947/10000000000)) ∧ ((9971006641/10000000000) ≤ Real.sin (3061/2048) ∧ Real.sin (3061/2048) ≤ (4985503321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-1638135911/10000000000) ≤ Real.cos (1777/1024) ∧ Real.cos (1777/1024) ≤ (-163813591/1000000000)) ∧ ((9864913113/10000000000) ≤ Real.sin (1777/1024) ∧ Real.sin (1777/1024) ≤ (4932456557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-3530642837/10000000000) ≤ Real.cos (989/512) ∧ Real.cos (989/512) ≤ (-882660709/2500000000)) ∧ ((73093677/78125000) ≤ Real.sin (989/512) ∧ Real.sin (989/512) ≤ (9355990657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-1006487157/2000000000) ≤ Real.cos (4297/2048) ∧ Real.cos (4297/2048) ≤ (-629054473/1250000000)) ∧ ((8641446063/10000000000) ≤ Real.sin (4297/2048) ∧ Real.sin (4297/2048) ≤ (540090379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1243039769/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5056587143/10000000000) := imul_nn (1243039769/2500000000) (5056587143/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (890995507/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (907451641/2000000000) := imul_nn (890995507/2000000000) (907451641/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3743039769/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15056587143/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (890995507/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (907451641/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1048635017/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2184502163/10000000000) := imul_nn (1048635017/5000000000) (2184502163/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2422017673/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4950219533/10000000000) := imul_nn (2422017673/5000000000) (4950219533/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1706942911/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8620544653/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9299012881/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4743738869/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (91541363/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (264371337/5000000000) := imul_nn (91541363/2000000000) (264371337/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4456838753/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4561204263/10000000000) := imul_nn (4456838753/10000000000) (4561204263/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (701085437/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (888491599/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6877925817/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14048682001/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-541126313/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-467163441/10000000000) := imul_px (-541126313/10000000000) (-467163441/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (977068789/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4015816637/10000000000) := imul_nn (977068789/2500000000) (4015816637/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4246502403/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17302668539/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1766412679/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9032249319/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-234726857/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-541957361/5000000000) := imul_px (-234726857/2000000000) (-541957361/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (210045929/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1737862687/5000000000) := imul_nn (210045929/625000000) (1737862687/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15812375327/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16218753817/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10512430827/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5385056003/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1419140959/2000000000) (-6670845841/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (689878273/312500000) (22819174813/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-704180571/1000000000) (-1625872083/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7938594231/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (30140127/31250000) := iadd (7938594231/10000000000) (30140127/31250000) (iadd (14980399941/10000000000) (4037082243/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16602994093/10000000000) (687269693/400000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4711924003/5000000000) (-886986351/1000000000) hM hI6 (by norm_num)
  have f3 := icmul (630137787/312500000) (5213588061/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4618505359/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6441181147/10000000000) := isub (4618505359/10000000000) (6441181147/10000000000) (isub (25472857603/10000000000) (26605590331/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7938594231/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4618505359/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (339/320) (6123645/16777216) (7938594231/10000000000) (4618505359/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (194323/262144) := imul_nn (192493/262144) (194323/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1511/2048) (915/262144) (by norm_num) hx2
  have hc2 : (3688012767/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7423028059/10000000000) := cos_encl2 _ (1511/2048) (isub (3688012767/5000000000) (7423028059/10000000000) (imul_nn (3699752129/5000000000) (1479909867/2000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-5869681/2500000000) (5869681/2500000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1675173939/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6752392219/10000000000) := sin_encl2 _ (1511/2048) (iadd (1675173939/2500000000) (6752392219/10000000000) (imul_nn (6726523499/10000000000) (1681641119/2500000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-25827743/10000000000) (25827743/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (247035487/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1005267877/2000000000) := imul_nn (247035487/500000000) (1005267877/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1122087791/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1143058287/2500000000) := imul_nn (1122087791/2500000000) (1143058287/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (747035487/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3005267877/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1122087791/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1143058287/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1220279/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1220279/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1197/1024) (5449/1048576) (by norm_num) hx3
  have hc3 : (3863346849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (791810353/2000000000) := cos_encl2 _ (1197/1024) (isub (3863346849/10000000000) (791810353/2000000000) (imul_nn (3911172901/10000000000) (3911225713/10000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-11956513/2500000000) (11956513/2500000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4591468373/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9223710941/10000000000) := sin_encl2 _ (1197/1024) (iadd (4591468373/5000000000) (9223710941/10000000000) (imul_nn (920326171/1000000000) (9203385977/10000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-5081241/2500000000) (5081241/2500000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (511761771/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (266759949/1250000000) := imul_nn (511761771/2500000000) (266759949/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (4865704433/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4971931271/10000000000) := imul_nn (4865704433/10000000000) (4971931271/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2123469603/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17160418977/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9354055597/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9544164419/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1539931/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1553573/1048576) := imul_nn (1539931/1048576) (1553573/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3021/2048) (6821/1048576) (by norm_num) hx4
  have hc4 : (890753957/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1020279137/10000000000) := cos_encl2 _ (3021/2048) (isub (890753957/10000000000) (1020279137/10000000000) (imul_nn (477753219/5000000000) (1866263/19531250) pt17.1 hd4.1 (by norm_num)) (imul_px (-64752481/10000000000) (64752481/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947817437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (622528717/625000000) := sin_encl2 _ (3021/2048) (iadd (9947817437/10000000000) (622528717/625000000) (imul_nn (199080663/200000000) (9954243759/10000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-6215713/10000000000) (6215713/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (199830461/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (233900101/5000000000) := imul_nn (199830461/5000000000) (233900101/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4463358103/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4566892317/10000000000) := imul_nn (4463358103/10000000000) (4566892317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8693708873/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17628219179/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (138174137/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (440970523/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (893763/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (893763/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3507/2048) (4029/524288) (by norm_num) hx5
  have hc5 : (-743705131/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-667606409/5000000000) := cos_encl2 _ (3507/2048) (isub (-743705131/5000000000) (-667606409/5000000000) (imul_py (-1411332377/10000000000) (-1411290703/10000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-15215577/2000000000) (15215577/2000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (988876811/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238843973/1250000000) := sin_encl2 _ (3507/2048) (iadd (988876811/1000000000) (1238843973/1250000000) (imul_nn (9899613787/10000000000) (9899906107/10000000000) pt18.2 hd5.1 (by norm_num)) (imul_nx (-10845677/10000000000) (10845677/10000000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-300767071/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-13164317/250000000) := imul_px (-300767071/5000000000) (-13164317/250000000) hp5 hc5 (by norm_num)
  have hi5 : (974967259/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (125252421/312500000) := imul_nn (974967259/2500000000) (125252421/312500000) hp5 hs5 (by norm_num)
  have hS5 : (4196470901/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17101646499/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1107330171/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17694467/9765625) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1990349/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2008371/1048576) := imul_nn (1990349/1048576) (2008371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3905/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-675543593/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-401916577/1250000000) := cos_encl2 _ (3905/2048) (isub (-675543593/2000000000) (-401916577/1250000000) (imul_py (-1648293077/5000000000) (-3296464427/10000000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-81131811/10000000000) (81131811/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2353081009/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9469331461/10000000000) := sin_encl2 _ (3905/2048) (iadd (2353081009/2500000000) (9469331461/10000000000) (imul_nn (1888130689/2000000000) (2360250513/2500000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-28329409/10000000000) (28329409/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-616429619/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-28529687/250000000) := imul_px (-616429619/5000000000) (-28529687/250000000) hp6 hc6 (by norm_num)
  have hi6 : (3340626813/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1728142031/5000000000) := imul_nn (3340626813/10000000000) (1728142031/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7776512183/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15960459019/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21057909549/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2157541827/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-6982700821/10000000000) (-3280716077/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1394263933/625000000) (23058728277/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1849288857/2500000000) (-85589061/125000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7928366679/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9650171243/10000000000) := iadd (7928366679/10000000000) (9650171243/10000000000) (iadd (15325522107/10000000000) (16497296123/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16476485187/10000000000) (17057740577/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4719622747/5000000000) (-888380559/1000000000) hM hI6 (by norm_num)
  have f3 := icmul (10021880439/5000000000) (5184426093/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (924517281/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6453225193/10000000000) := isub (924517281/2000000000) (6453225193/10000000000) (isub (25360290777/10000000000) (26496986071/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7928366679/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (924517281/2000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (171/160) (6123645/16777216) (7928366679/10000000000) (924517281/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (21/20) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388469/524288) := imul_nn (381579/524288) (388469/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (47/64) (3445/524288) (by norm_num) hx2
  have hc2 : (7378304443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (746652983/1000000000) := cos_encl2 _ (47/64) (isub (7378304443/10000000000) (746652983/1000000000) (imul_nn (3711168509/5000000000) (1484499451/2000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-1761303/400000000) (1761303/400000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3326158637/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (675000567/1000000000) := sin_encl2 _ (47/64) (iadd (3326158637/5000000000) (675000567/1000000000) (imul_nn (6701089139/10000000000) (1340246761/2000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-9754373/2000000000) (9754373/2000000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (977799703/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1000266957/2000000000) := imul_nn (977799703/2000000000) (1000266957/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4407946233/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2260691307/5000000000) := imul_nn (4407946233/10000000000) (2260691307/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2977799703/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3000266957/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4407946233/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2260691307/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231639/1048576) := imul_nn (1209577/1048576) (1231639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (149/128) (11031/1048576) (by norm_num) hx3
  have hc3 : (482410127/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (810546941/2000000000) := cos_encl2 _ (149/128) (isub (482410127/1250000000) (810546941/2000000000) (imul_nn (988974601/2500000000) (3956117317/10000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-24154347/2500000000) (24154347/2500000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9142052069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9225796839/10000000000) := sin_encl2 _ (149/128) (iadd (9142052069/10000000000) (9225796839/10000000000) (imul_nn (183673407/200000000) (4592089279/5000000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-41618281/10000000000) (41618281/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (402018039/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1073699017/5000000000) := imul_nn (402018039/2000000000) (1073699017/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1190399789/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4888417189/10000000000) := imul_nn (1190399789/2500000000) (4888417189/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1689908871/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17148732819/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9169545389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9409799803/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (381579/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (388469/262144) := imul_nn (381579/262144) (388469/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (47/32) (3445/262144) (by norm_num) hx4
  have hc4 : (443936233/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (229885153/2000000000) := cos_encl2 _ (47/32) (isub (443936233/5000000000) (229885153/2000000000) (imul_nn (254651283/2500000000) (1018693099/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-65366333/5000000000) (65366333/5000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1241716449/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980682597/5000000000) := sin_encl2 _ (47/32) (iadd (1241716449/1250000000) (4980682597/5000000000) (imul_nn (4973559441/5000000000) (621748619/625000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-1338729/1000000000) (1338729/1000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (389831853/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (128930347/2500000000) := imul_nn (389831853/10000000000) (128930347/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2180766467/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2234719821/5000000000) := imul_nn (2180766467/5000000000) (2234719821/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17288920563/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17664454207/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13531078323/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2775847889/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (885999/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901905/524288) := imul_nn (885999/524288) (901905/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (873/512) (7953/524288) (by norm_num) hx5
  have hc5 : (-372277991/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1188306191/10000000000) := cos_encl2 _ (873/512) (isub (-372277991/2500000000) (-1188306191/10000000000) (imul_py (-1338786093/10000000000) (-669316031/5000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-150325871/10000000000) (150325871/10000000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9888528989/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4965142813/5000000000) := sin_encl2 _ (873/512) (iadd (9888528989/10000000000) (4965142813/5000000000) (imul_nn (2477209307/2500000000) (9909977387/10000000000) pt29.2 hd5.1 (by norm_num)) (imul_nx (-20308239/10000000000) (20308239/10000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-146816721/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-456998459/10000000000) := imul_px (-146816721/2500000000) (-456998459/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3802927691/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3916245409/10000000000) := imul_nn (3802927691/10000000000) (3916245409/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16701653679/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4301863937/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8667003007/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8897742427/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (493081/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (501991/262144) := imul_nn (493081/262144) (501991/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3887/2048) (4455/262144) (by norm_num) hx6
  have hc6 : (-3374413419/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3052087213/10000000000) := cos_encl2 _ (3887/2048) (isub (-3374413419/10000000000) (-3052087213/10000000000) (imul_py (-160674117/500000000) (-803254573/2500000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-160931079/10000000000) (160931079/10000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4706816007/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1904844477/2000000000) := sin_encl2 _ (3887/2048) (iadd (4706816007/5000000000) (1904844477/2000000000) (imul_nn (1183530433/1250000000) (1893922187/2000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-1092229/200000000) (1092229/200000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-598824763/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1053342199/10000000000) := imul_px (-598824763/5000000000) (-1053342199/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (649770151/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (105635771/312500000) := imul_nn (649770151/2000000000) (105635771/312500000) hp6 hs6 (by norm_num)
  have hS6 : (15504004153/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16154113549/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20582856769/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10587914763/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-3407508327/5000000000) (-6298501687/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (21611999607/10000000000) (11315833903/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1796474289/2500000000) (-3160026597/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7611085797/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (400524517/400000000) := iadd (7611085797/10000000000) (400524517/400000000) (iadd (14796982953/10000000000) (16333166119/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (406980109/250000000) (2158088607/1250000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4466776541/5000000000) (-4180892781/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (1949310453/1000000000) (316907313/156250000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (435892189/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (209536169/312500000) := isub (435892189/1000000000) (209536169/312500000) (isub (12320494961/5000000000) (13099130969/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7611085797/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (435892189/1000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (37/64) (19/32) (171/160) (5954583/16777216) (7611085797/10000000000) (435892189/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (171/160) ≤ t) (h4 : t ≤ (69/64)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (69/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (388393/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (391895/524288) := imul_nn (388393/524288) (391895/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (381/512) (1751/524288) (by norm_num) hx2
  have hc2 : (7334040023/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1475864841/2000000000) := cos_encl2 _ (381/512) (isub (7334040023/10000000000) (1475864841/2000000000) (imul_nn (7356661599/10000000000) (7356702629/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-2827697/1250000000) (2827697/1250000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6748790987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3398984059/5000000000) := sin_encl2 _ (381/512) (iadd (6748790987/10000000000) (3398984059/5000000000) (imul_nn (846670083/1250000000) (6773398441/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-24569677/10000000000) (24569677/10000000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2456293217/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2498373143/5000000000) := imul_nn (2456293217/5000000000) (2498373143/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (904113393/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4603093861/10000000000) := imul_nn (904113393/2000000000) (4603093861/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7456293217/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7498373143/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (904113393/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4603093861/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1230983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1241977/1048576) := imul_nn (1230983/1048576) (1241977/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2415/2048) (5497/1048576) (by norm_num) hx3
  have hc3 : (3768143591/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (77302123/200000000) := cos_encl2 _ (2415/2048) (isub (3768143591/10000000000) (77302123/200000000) (imul_nn (3816598647/10000000000) (1908325547/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-3028441/625000000) (3028441/625000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4611435781/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9263014999/10000000000) := sin_encl2 _ (2415/2048) (iadd (4611435781/5000000000) (9263014999/10000000000) (imul_nn (369715191/400000000) (4621503393/5000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-20008213/10000000000) (20008213/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1996602337/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2083439329/10000000000) := imul_nn (1996602337/10000000000) (2083439329/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (122171611/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (998623531/2000000000) := imul_nn (122171611/250000000) (998623531/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16909188771/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3416037123/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1881486281/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2399052879/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (391895/262144) := imul_nn (388393/262144) (391895/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (381/256) (1751/262144) (by norm_num) hx4
  have hc4 : (189407061/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (445391399/5000000000) := cos_encl2 _ (381/256) (isub (189407061/2500000000) (445391399/5000000000) (imul_nn (824196327/10000000000) (164842943/2000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-66568083/10000000000) (66568083/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247929/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4985740497/5000000000) := sin_encl2 _ (381/256) (iadd (9960247929/10000000000) (4985740497/5000000000) (imul_nn (99657533/100000000) (9965975623/10000000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-5505371/10000000000) (5505371/10000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (16996523/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (408425849/10000000000) := imul_nn (16996523/500000000) (408425849/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4468935381/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4571945709/10000000000) := imul_nn (4468935381/10000000000) (4571945709/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17249119231/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2186076433/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6938183393/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (566726289/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (225431/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (227433/131072) := imul_nn (225431/131072) (227433/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1769/1024) (1001/131072) (by norm_num) hx5
  have hc5 : (-818225543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-148553753/1000000000) := cos_encl2 _ (1769/1024) (isub (-818225543/5000000000) (-148553753/1000000000) (imul_py (-156101707/1000000000) (-780485773/5000000000) pt38.1 hd5.1 (by norm_num)) (imul_px (-2357313/312500000) (2357313/312500000) pt38.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9865200297/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4944665697/5000000000) := sin_encl2 _ (1769/1024) (iadd (9865200297/10000000000) (4944665697/5000000000) (imul_nn (4938560911/5000000000) (9877409869/10000000000) pt38.2 hd5.1 (by norm_num)) (imul_nx (-476861/400000000) (476861/400000000) pt38.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-661808799/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-585856777/10000000000) := imul_px (-661808799/10000000000) (-585856777/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3890574513/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (39994147/100000000) := imul_nn (3890574513/10000000000) (39994147/100000000) hp5 hs5 (by norm_num)
  have hS5 : (518353451/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16902754687/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17766941299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (726702877/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2007959/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2025577/1048576) := imul_nn (2007959/1048576) (2025577/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3939/2048) (8809/1048576) (by norm_num) hx6
  have hc6 : (-176585123/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3373895819/10000000000) := cos_encl2 _ (3939/2048) (isub (-176585123/500000000) (-3373895819/10000000000) (imul_py (-1726430031/5000000000) (-3452738217/10000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-39421199/5000000000) (39421199/5000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9355636721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9413982279/10000000000) := sin_encl2 _ (3939/2048) (iadd (9355636721/10000000000) (9413982279/10000000000) (imul_nn (1173080489/1250000000) (586560943/625000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-29007191/10000000000) (29007191/10000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-644531611/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-299366203/2500000000) := imul_px (-644531611/5000000000) (-299366203/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3320507323/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3436081739/10000000000) := imul_nn (3320507323/10000000000) (3436081739/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1529824721/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (125642319/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10543724311/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (675114177/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1099979/524288) := imul_nn (1090357/524288) (1099979/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2139/1024) (4811/524288) (by norm_num) hx7
  have hc7 : (-5031771809/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-974424221/2000000000) := cos_encl2 _ (2139/1024) (isub (-5031771809/10000000000) (-974424221/2000000000) (imul_py (-4952050703/10000000000) (-4951842211/10000000000) pt40.1 hd7.1 (by norm_num)) (imul_px (-39860553/5000000000) (39860553/5000000000) pt40.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1080244263/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (873320243/1000000000) := sin_encl2 _ (2139/1024) (iadd (1080244263/1250000000) (873320243/1000000000) (imul_nn (8687395381/10000000000) (8687761153/10000000000) pt40.2 hd7.1 (by norm_num)) (imul_nx (-45441277/10000000000) (45441277/10000000000) pt40.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1684044291/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1581778207/10000000000) := imul_px (-1684044291/10000000000) (-1581778207/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (561137721/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2922847111/10000000000) := imul_nn (561137721/2000000000) (2922847111/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13614202919/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3530877917/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23893137227/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (981060031/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1235807271/2000000000) (-358968241/625000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25535790411/10000000000) (26442633649/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-11788310037/10000000000) (-11072447449/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7568444019/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1203336793/1250000000) := iadd (7568444019/10000000000) (1203336793/1250000000) (iadd (2419594257/1250000000) (20699141793/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14550179369/10000000000) (7613455509/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1073034409/1000000000) (-10079917267/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (3927964047/2000000000) (20459929777/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4170166859/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6317434873/10000000000) := isub (4170166859/10000000000) (6317434873/10000000000) (isub (6157524159/2500000000) (6489313777/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7568444019/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4170166859/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (37/64) (69/64) (5615035/16777216) (7568444019/10000000000) (4170166859/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (69/64) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (69/64) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (783473/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (783473/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1537/2048) (3471/1048576) (by norm_num) hx2
  have hc2 : (3645471989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3668067479/5000000000) := cos_encl2 _ (1537/2048) (isub (3645471989/5000000000) (3668067479/5000000000) (imul_nn (7313519433/10000000000) (7313559503/10000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-4515091/2000000000) (4515091/2000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6795712751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844168859/10000000000) := sin_encl2 _ (1537/2048) (iadd (6795712751/10000000000) (6844168859/10000000000) (imul_nn (3409961061/5000000000) (106561867/156250000) pt43.2 hd2.1 (by norm_num)) (imul_px (-24209371/10000000000) (24209371/10000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (976743851/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2483750821/5000000000) := imul_nn (976743851/2000000000) (2483750821/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (227599837/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (579297209/1250000000) := imul_nn (227599837/500000000) (579297209/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2976743851/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7483750821/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (227599837/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (579297209/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241687/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252777/1048576) := imul_nn (1241687/1048576) (1252777/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (609/512) (5545/1048576) (by norm_num) hx3
  have hc3 : (3672540599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3770757733/10000000000) := cos_encl2 _ (609/512) (isub (3672540599/10000000000) (3770757733/10000000000) (imul_nn (3721623147/10000000000) (744335037/2000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-12270637/2500000000) (12270637/2500000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (926184531/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9301336451/10000000000) := sin_encl2 _ (609/512) (iadd (926184531/1000000000) (9301336451/10000000000) (imul_nn (9281525991/10000000000) (928165577/1000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-19680681/10000000000) (19680681/10000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1945945787/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1016290971/5000000000) := imul_nn (1945945787/10000000000) (1016290971/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4907515213/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (626721797/1250000000) := imul_nn (4907515213/10000000000) (626721797/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8414832521/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (132813153/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9459511953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (603009503/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1566947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1566947/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1537/1024) (6941/1048576) (by norm_num) hx4
  have hc4 : (25263279/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (763663777/10000000000) := cos_encl2 _ (1537/1024) (isub (25263279/400000000) (763663777/10000000000) (imul_nn (697615233/10000000000) (697630519/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-33016629/5000000000) (33016629/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1246349927/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2495063459/2500000000) := sin_encl2 _ (1537/1024) (iadd (1246349927/1250000000) (2495063459/2500000000) (imul_nn (9975417349/10000000000) (9975635903/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-4617933/10000000000) (4617933/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (283376383/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (175070751/5000000000) := imul_nn (283376383/10000000000) (175070751/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4473669591/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1143992019/2500000000) := imul_nn (4473669591/10000000000) (1143992019/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (684521657/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8675112543/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1741647693/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3556030031/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1819371/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835285/1048576) := imul_nn (1819371/1048576) (1835285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3569/2048) (7957/1048576) (by norm_num) hx5
  have hc5 : (-178510983/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1635529143/10000000000) := cos_encl2 _ (3569/2048) (isub (-178510983/1000000000) (-1635529143/10000000000) (imul_py (-1710344109/10000000000) (-106893429/625000000) pt46.1 hd5.1 (by norm_num)) (imul_px (-74765721/10000000000) (74765721/10000000000) pt46.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9839388129/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77075229/78125000) := sin_encl2 _ (3569/2048) (iadd (9839388129/10000000000) (77075229/78125000) (imul_nn (4926183441/5000000000) (9852650559/10000000000) pt46.2 hd5.1 (by norm_num)) (imul_nx (-12978753/10000000000) (12978753/10000000000) pt46.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-721928937/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-645009509/10000000000) := imul_px (-721928937/10000000000) (-645009509/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (970098719/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3989829173/10000000000) := imul_nn (970098719/2500000000) (3989829173/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2048889061/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16705215577/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (890678821/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18213949297/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2025161/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2025161/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3973/2048) (9015/1048576) (by norm_num) hx6
  have hc6 : (-3688364561/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-881966693/2500000000) := cos_encl2 _ (3973/2048) (isub (-3688364561/10000000000) (-881966693/2500000000) (imul_py (-1804091171/5000000000) (-3608048991/10000000000) pt47.1 hd6.1 (by norm_num)) (imul_px (-80182219/10000000000) (80182219/10000000000) pt47.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9294996001/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9357382467/10000000000) := sin_encl2 _ (3973/2048) (iadd (9294996001/10000000000) (9357382467/10000000000) (imul_nn (4663008447/5000000000) (4663180787/5000000000) pt47.2 hd6.1 (by norm_num)) (imul_nx (-31020893/10000000000) (31020893/10000000000) pt47.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1346244527/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1252112261/10000000000) := imul_px (-1346244527/10000000000) (-1252112261/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (206186543/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1707711469/5000000000) := imul_nn (206186543/625000000) (1707711469/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15044867961/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3863275829/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5278140277/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4325874447/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (2199587/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2218973/1048576) := imul_nn (2199587/1048576) (2218973/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4315/2048) (9693/1048576) (by norm_num) hx7
  have hc7 : (-5187659929/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-628562889/1250000000) := cos_encl2 _ (4315/2048) (isub (-5187659929/10000000000) (-628562889/1250000000) (imul_py (-2554095323/5000000000) (-1021594479/2000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-79469283/10000000000) (79469283/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4274647617/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1728820483/2000000000) := sin_encl2 _ (4315/2048) (iadd (4274647617/5000000000) (1728820483/2000000000) (imul_nn (8596515171/10000000000) (4298441239/5000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-47219937/10000000000) (47219937/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-347243453/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-20406863/125000000) := imul_px (-347243453/2000000000) (-20406863/125000000) hp7 hc7 (by norm_num)
  have hi7 : (173475379/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (115721077/400000000) := imul_nn (173475379/625000000) (115721077/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1663581337/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3455138569/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5972041793/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (613059979/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-377905781/625000000) (-1403646753/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (3219303779/1250000000) (26668109087/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2430704171/2000000000) (-142848041/125000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7554416881/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1925135759/2000000000) := iadd (7554416881/10000000000) (1925135759/2000000000) (iadd (2463492217/1250000000) (842140883/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14348389031/10000000000) (1878731597/1250000000) hT hS7 (by norm_num)
  have f2 := imul_py (-10728549633/10000000000) (-403112821/400000000) hM hI7 (by norm_num)
  have f3 := icmul (1214327653/625000000) (810047539/400000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4175021081/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6329159961/10000000000) := isub (4175021081/10000000000) (6329159961/10000000000) (isub (6106552389/2500000000) (25758402409/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7554416881/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4175021081/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (37/64) (87/80) (5615035/16777216) (7554416881/10000000000) (4175021081/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (171/160) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (776305/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (776305/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (765/1024) (7055/1048576) (by norm_num) hx2
  have hc2 : (3645471837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691272277/5000000000) := cos_encl2 _ (765/1024) (isub (3645471837/5000000000) (3691272277/5000000000) (imul_nn (3668330541/5000000000) (3668413573/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-1428669/312500000) (1428669/312500000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (421587809/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844285619/10000000000) := sin_encl2 _ (765/1024) (iadd (421587809/625000000) (6844285619/10000000000) (imul_nn (3397384191/5000000000) (6794922181/10000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-24681719/5000000000) (24681719/5000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4831111683/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (24725393/50000000) := imul_nn (4831111683/10000000000) (24725393/50000000) hp2 hc2 (by norm_num)
  have hi2 : (2234813907/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4584534519/10000000000) := imul_nn (2234813907/5000000000) (4584534519/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14831111683/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (74725393/50000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2234813907/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4584534519/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (156631/131072) := imul_nn (153897/131072) (156631/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1213/1024) (1367/131072) (by norm_num) hx3
  have hc3 : (1835067547/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3863562483/10000000000) := cos_encl2 _ (1213/1024) (isub (1835067547/5000000000) (3863562483/10000000000) (imul_nn (3766746353/10000000000) (470868903/1250000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-96611259/10000000000) (96611259/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (461179109/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302659929/10000000000) := sin_encl2 _ (1213/1024) (iadd (461179109/500000000) (9302659929/10000000000) (imul_nn (1852573831/2000000000) (4631686477/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-1571479/400000000) (1571479/400000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (955787171/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2047162493/10000000000) := imul_nn (955787171/5000000000) (2047162493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (480406377/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4929144169/10000000000) := imul_nn (480406377/1000000000) (4929144169/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (669707441/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16992241093/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (144901431/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (297302459/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (395223/262144) := imul_nn (388393/262144) (395223/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3061/2048) (3415/262144) (by norm_num) hx4
  have hc4 : (630979167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (890832157/10000000000) := cos_encl2 _ (3061/2048) (isub (630979167/10000000000) (890832157/10000000000) (imul_nn (760873377/10000000000) (760937947/10000000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-12989421/1000000000) (12989421/1000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980919527/10000000000) := sin_encl2 _ (3061/2048) (iadd (9960247677/10000000000) (9980919527/10000000000) (imul_nn (4985080281/5000000000) (4985503321/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-1982577/2000000000) (1982577/2000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (138519769/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (15987851/400000000) := imul_nn (138519769/5000000000) (15987851/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4373175163/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4478213229/10000000000) := imul_nn (4373175163/10000000000) (4478213229/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17019725563/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2173992171/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13646866747/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13991891917/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1803641/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1835655/1048576) := imul_nn (1803641/1048576) (1835655/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1777/1024) (16007/1048576) (by norm_num) hx5
  have hc5 : (-357745679/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-743676277/5000000000) := cos_encl2 _ (1777/1024) (isub (-357745679/2000000000) (-743676277/5000000000) (imul_py (-1638135911/10000000000) (-818972519/5000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-37648121/2500000000) (37648121/2500000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9838756773/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9889920021/10000000000) := sin_encl2 _ (1777/1024) (iadd (9838756773/10000000000) (9889920021/10000000000) (imul_nn (61648523/62500000) (4932456557/5000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-25006907/10000000000) (25006907/10000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-352713891/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-915209/16000000) := imul_px (-352713891/5000000000) (-915209/16000000) hp5 hc5 (by norm_num)
  have hi5 : (1891893153/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (975081567/2500000000) := imul_nn (1891893153/5000000000) (975081567/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (16314297781/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16819931743/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17430653053/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3578443637/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (2007753/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2043191/1048576) := imul_nn (2007753/1048576) (2043191/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (989/512) (17719/1048576) (by norm_num) hx6
  have hc6 : (-184437091/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3372039769/10000000000) := cos_encl2 _ (989/512) (isub (-184437091/500000000) (-3372039769/10000000000) (imul_py (-3530642837/10000000000) (-27579209/78125000) pt53.1 hd6.1 (by norm_num)) (imul_px (-158098983/10000000000) (158098983/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4647496757/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1176956501/1250000000) := sin_encl2 _ (989/512) (iadd (4647496757/5000000000) (1176956501/1250000000) (imul_nn (1870930973/2000000000) (9355990657/10000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-59661351/10000000000) (59661351/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-261842243/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1163764839/10000000000) := imul_px (-261842243/2000000000) (-1163764839/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (400988251/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1670905393/5000000000) := imul_nn (400988251/1250000000) (1670905393/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7502543283/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1957020863/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20638559061/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21234028971/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (1090357/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1109707/524288) := imul_nn (1090357/524288) (1109707/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4297/2048) (9675/524288) (by norm_num) hx7
  have hc7 : (-5191901557/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4872113151/10000000000) := cos_encl2 _ (4297/2048) (isub (-5191901557/10000000000) (-4872113151/10000000000) (imul_py (-1006487157/2000000000) (-5031578923/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-39866443/2500000000) (39866443/2500000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2136777039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2183578153/2500000000) := sin_encl2 _ (4297/2048) (iadd (2136777039/2500000000) (2183578153/2500000000) (imul_nn (539998419/625000000) (540090379/625000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-23216637/2500000000) (23216637/2500000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-421399843/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1534405773/10000000000) := imul_px (-421399843/2500000000) (-1534405773/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (672948867/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1417838117/5000000000) := imul_nn (672948867/2500000000) (1417838117/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6659743597/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14121761131/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23330354529/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4813941041/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2978808989/5000000000) (-676380209/1250000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12467158201/5000000000) (26175804411/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2949798901/2500000000) (-10740840411/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (358875141/500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1252990291/1250000000) := iadd (358875141/500000000) (1252990291/1250000000) (iadd (2372087303/1250000000) (20764762739/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7117600969/5000000000) (1535741523/1000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2538601721/2500000000) (-9477956527/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (4710642069/2500000000) (9924866819/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3863424827/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3334626919/5000000000) := isub (3863424827/10000000000) (3334626919/5000000000) (isub (4742631693/2000000000) (12755911057/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (358875141/500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3863424827/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (37/64) (19/32) (87/80) (170215/524288) (358875141/500000000) (3863424827/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (21/20) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  rcases le_total t (171/160) with g1 | g1
  · 
    rcases le_total σ (37/64) with g2 | g2
    · 
      rcases le_total t (339/320) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (37/64) with g4 | g4
    · 
      rcases le_total t (69/64) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (19/32) → (21/20) ≤ |s.im| → |s.im| ≤ (87/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c57
end EM

#print axioms EM.RB_T120_c57.zeta_ne_zero_rect
