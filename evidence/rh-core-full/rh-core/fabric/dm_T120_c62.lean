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

namespace RB_T120_c62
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

theorem logb45 : (1903331244884683/500000000000000) ≤ Real.log (((45:ℕ)):ℝ) ∧ Real.log (((45:ℕ)):ℝ) ≤ (3806662489771229/1000000000000000) :=
  log_next 44 (by norm_num) 40 (946047408479327/250000000000000) (378418963391917/100000000000000) (1903331244884683/500000000000000) (3806662489771229/1000000000000000) logb44.1 logb44.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb46 : (3828641396488141/1000000000000000) ≤ Real.log (((46:ℕ)):ℝ) ∧ Real.log (((46:ℕ)):ℝ) ≤ (765728279298001/200000000000000) :=
  log_next 45 (by norm_num) 40 (1903331244884683/500000000000000) (3806662489771229/1000000000000000) (3828641396488141/1000000000000000) (765728279298001/200000000000000) logb45.1 logb45.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb47 : (240634225106819/62500000000000) ≤ Real.log (((47:ℕ)):ℝ) ∧ Real.log (((47:ℕ)):ℝ) ≤ (3850147601710969/1000000000000000) :=
  log_next 46 (by norm_num) 40 (3828641396488141/1000000000000000) (765728279298001/200000000000000) (240634225106819/62500000000000) (3850147601710969/1000000000000000) logb46.1 logb46.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb48 : (483900126363367/125000000000000) ≤ Real.log (((48:ℕ)):ℝ) ∧ Real.log (((48:ℕ)):ℝ) ≤ (1935600505454401/500000000000000) :=
  log_next 47 (by norm_num) 40 (240634225106819/62500000000000) (3850147601710969/1000000000000000) (483900126363367/125000000000000) (1935600505454401/500000000000000) logb47.1 logb47.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb49 : (3891820298109671/1000000000000000) ≤ Real.log (((49:ℕ)):ℝ) ∧ Real.log (((49:ℕ)):ℝ) ≤ (1945910149055769/500000000000000) :=
  log_next 48 (by norm_num) 40 (483900126363367/125000000000000) (1935600505454401/500000000000000) (3891820298109671/1000000000000000) (1945910149055769/500000000000000) logb48.1 logb48.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb50 : (391202300542719/100000000000000) ≤ Real.log (((50:ℕ)):ℝ) ∧ Real.log (((50:ℕ)):ℝ) ≤ (1956011502714529/500000000000000) :=
  log_next 49 (by norm_num) 40 (3891820298109671/1000000000000000) (1945910149055769/500000000000000) (391202300542719/100000000000000) (1956011502714529/500000000000000) logb49.1 logb49.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((352601843/500000000) ≤ Real.cos (807/1024) ∧ Real.cos (807/1024) ≤ (7052036861/10000000000)) ∧ ((22156399/31250000) ≤ Real.sin (807/1024) ∧ Real.sin (807/1024) ≤ (7090047681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1581244773/5000000000) ≤ Real.cos (1279/1024) ∧ Real.cos (1279/1024) ≤ (3162489547/10000000000)) ∧ ((2371690587/2500000000) ≤ Real.sin (1279/1024) ∧ Real.sin (1279/1024) ≤ (9486762349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3998663/15625000) ≤ Real.cos (3747/2048) ∧ Real.cos (3747/2048) ≤ (-2559144319/10000000000)) ∧ ((483349719/500000000) ≤ Real.sin (3747/2048) ∧ Real.sin (3747/2048) ≤ (9666994381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2245799217/5000000000) ≤ Real.cos (4171/2048) ∧ Real.cos (4171/2048) ≤ (-4491598433/10000000000)) ∧ ((8934514173/10000000000) ≤ Real.sin (4171/2048) ∧ Real.sin (4171/2048) ≤ (4467257087/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-747614499/1250000000) ≤ Real.cos (2265/1024) ∧ Real.cos (2265/1024) ≤ (-5980915991/10000000000)) ∧ ((8014277503/10000000000) ≤ Real.sin (2265/1024) ∧ Real.sin (2265/1024) ≤ (62611543/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3998400579/5000000000) ≤ Real.cos (5115/2048) ∧ Real.cos (5115/2048) ≤ (-7996801157/10000000000)) ∧ ((1501065689/2500000000) ≤ Real.sin (5115/2048) ∧ Real.sin (5115/2048) ≤ (6004262757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8656219333/10000000000) ≤ Real.cos (335/128) ∧ Real.cos (335/128) ≤ (-2164054833/2500000000)) ∧ ((5006981811/10000000000) ≤ Real.sin (335/128) ∧ Real.sin (335/128) ≤ (1251745453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9147099591/10000000000) ≤ Real.cos (2791/1024) ∧ Real.cos (2791/1024) ≤ (-914709959/1000000000)) ∧ ((2020554941/5000000000) ≤ Real.sin (2791/1024) ∧ Real.sin (2791/1024) ≤ (4041109883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9502104921/10000000000) ≤ Real.cos (5785/2048) ∧ Real.cos (5785/2048) ≤ (-237552623/250000000)) ∧ ((1558043811/5000000000) ≤ Real.sin (5785/2048) ∧ Real.sin (5785/2048) ≤ (3116087623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4872779383/5000000000) ≤ Real.cos (5971/2048) ∧ Real.cos (5971/2048) ≤ (-1949111753/2000000000)) ∧ ((224144693/1000000000) ≤ Real.sin (5971/2048) ∧ Real.sin (5971/2048) ≤ (2241446931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-623045249/625000000) ≤ Real.cos (1649/512) ∧ Real.cos (1649/512) ≤ (-9968723983/10000000000)) ∧ ((-790279789/10000000000) ≤ Real.sin (1649/512) ∧ Real.sin (1649/512) ≤ (-197569947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9896424577/10000000000) ≤ Real.cos (6729/2048) ∧ Real.cos (6729/2048) ≤ (-77315817/78125000)) ∧ ((-1435541923/10000000000) ≤ Real.sin (6729/2048) ∧ Real.sin (6729/2048) ≤ (-717770961/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9789437073/10000000000) ≤ Real.cos (6855/2048) ∧ Real.cos (6855/2048) ≤ (-611839817/625000000)) ∧ ((-2041303949/10000000000) ≤ Real.sin (6855/2048) ∧ Real.sin (6855/2048) ≤ (-510325987/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-120679647/125000000) ≤ Real.cos (3487/1024) ∧ Real.cos (3487/1024) ≤ (-9654371759/10000000000)) ∧ ((-2606358751/10000000000) ≤ Real.sin (3487/1024) ∧ Real.sin (3487/1024) ≤ (-2085087/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-4747206519/5000000000) ≤ Real.cos (443/128) ∧ Real.cos (443/128) ≤ (-9494413037/10000000000)) ∧ ((-1569722991/5000000000) ≤ Real.sin (443/128) ∧ Real.sin (443/128) ≤ (-3139445981/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-9315734523/10000000000) ≤ Real.cos (1799/512) ∧ Real.cos (1799/512) ≤ (-4657867261/5000000000)) ∧ ((-3635531639/10000000000) ≤ Real.sin (1799/512) ∧ Real.sin (1799/512) ≤ (-1817765819/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2280297717/2500000000) ≤ Real.cos (7299/2048) ∧ Real.cos (7299/2048) ≤ (-9121190867/10000000000)) ∧ ((-1024813311/2500000000) ≤ Real.sin (7299/2048) ∧ Real.sin (7299/2048) ≤ (-4099253243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-4455120199/5000000000) ≤ Real.cos (7399/2048) ∧ Real.cos (7399/2048) ≤ (-8910240397/10000000000)) ∧ ((-4539561219/10000000000) ≤ Real.sin (7399/2048) ∧ Real.sin (7399/2048) ≤ (-2269780609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8690156071/10000000000) ≤ Real.cos (3747/1024) ∧ Real.cos (3747/1024) ≤ (-869015607/1000000000)) ∧ ((-154620211/312500000) ≤ Real.sin (3747/1024) ∧ Real.sin (3747/1024) ≤ (-4947846751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-4230900263/5000000000) ≤ Real.cos (7585/2048) ∧ Real.cos (7585/2048) ≤ (-338472021/400000000)) ∧ ((-1065794199/2000000000) ≤ Real.sin (7585/2048) ∧ Real.sin (7585/2048) ≤ (-2664485497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-319398063/400000000) ≤ Real.cos (7757/2048) ∧ Real.cos (7757/2048) ≤ (-3992475787/5000000000)) ∧ ((-3010006161/5000000000) ≤ Real.sin (7757/2048) ∧ Real.sin (7757/2048) ≤ (-6020012321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-7737580733/10000000000) ≤ Real.cos (7839/2048) ∧ Real.cos (7839/2048) ≤ (-1934395183/2500000000)) ∧ ((-1266962421/2000000000) ≤ Real.sin (7839/2048) ∧ Real.sin (7839/2048) ≤ (-791851513/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-7487524969/10000000000) ≤ Real.cos (3959/1024) ∧ Real.cos (3959/1024) ≤ (-935940621/1250000000)) ∧ ((-6628496801/10000000000) ≤ Real.sin (3959/1024) ∧ Real.sin (3959/1024) ≤ (-8285621/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-1809111771/2500000000) ≤ Real.cos (3997/1024) ∧ Real.cos (3997/1024) ≤ (-7236447083/10000000000)) ∧ ((-3450863429/5000000000) ≤ Real.sin (3997/1024) ∧ Real.sin (3997/1024) ≤ (-6901726857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-279295967/400000000) ≤ Real.cos (2017/512) ∧ Real.cos (2017/512) ≤ (-3491199587/5000000000)) ∧ ((-7158638263/10000000000) ≤ Real.sin (2017/512) ∧ Real.sin (2017/512) ≤ (-3579319131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-840808199/1250000000) ≤ Real.cos (2035/512) ∧ Real.cos (2035/512) ≤ (-6726465591/10000000000)) ∧ ((-924954903/1250000000) ≤ Real.sin (2035/512) ∧ Real.sin (2035/512) ≤ (-7399639223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-3236695611/5000000000) ≤ Real.cos (8209/2048) ∧ Real.cos (8209/2048) ≤ (-6473391221/10000000000)) ∧ ((-7622021129/10000000000) ≤ Real.sin (8209/2048) ∧ Real.sin (8209/2048) ≤ (-952752641/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-6216794841/10000000000) ≤ Real.cos (8277/2048) ∧ Real.cos (8277/2048) ≤ (-155419871/250000000)) ∧ ((-1958179351/2500000000) ≤ Real.sin (8277/2048) ∧ Real.sin (8277/2048) ≤ (-7832717403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-1092068833/2000000000) ≤ Real.cos (2117/512) ∧ Real.cos (2117/512) ≤ (-1365086041/2500000000)) ∧ ((-1675525489/2000000000) ≤ Real.sin (2117/512) ∧ Real.sin (2117/512) ≤ (-2094406861/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-40690861/78125000) ≤ Real.cos (8529/2048) ∧ Real.cos (8529/2048) ≤ (-5208430207/10000000000)) ∧ ((-2134131187/2500000000) ≤ Real.sin (8529/2048) ∧ Real.sin (8529/2048) ≤ (-8536524747/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-496037777/1000000000) ≤ Real.cos (2147/512) ∧ Real.cos (2147/512) ≤ (-4960377769/10000000000)) ∧ ((-8683009409/10000000000) ≤ Real.sin (2147/512) ∧ Real.sin (2147/512) ≤ (-67836011/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-943364419/2000000000) ≤ Real.cos (8645/2048) ∧ Real.cos (8645/2048) ≤ (-2358411047/5000000000)) ∧ ((-8817686167/10000000000) ≤ Real.sin (8645/2048) ∧ Real.sin (8645/2048) ≤ (-4408843083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-894796061/2000000000) ≤ Real.cos (8701/2048) ∧ Real.cos (8701/2048) ≤ (-279623769/625000000)) ∧ ((-4471674749/5000000000) ≤ Real.sin (8701/2048) ∧ Real.sin (8701/2048) ≤ (-8943349497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2116109037/5000000000) ≤ Real.cos (2189/512) ∧ Real.cos (2189/512) ≤ (-4232218073/10000000000)) ∧ ((-2265065261/2500000000) ≤ Real.sin (2189/512) ∧ Real.sin (2189/512) ≤ (-9060261043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-1995940529/5000000000) ≤ Real.cos (4405/1024) ∧ Real.cos (4405/1024) ≤ (-3991881057/10000000000)) ∧ ((-2292172627/2500000000) ≤ Real.sin (4405/1024) ∧ Real.sin (4405/1024) ≤ (-9168690507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-3757820607/10000000000) ≤ Real.cos (4431/1024) ∧ Real.cos (4431/1024) ≤ (-1878910303/5000000000)) ∧ ((-4633540339/5000000000) ≤ Real.sin (4431/1024) ∧ Real.sin (4431/1024) ≤ (-9267080677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-3525907327/10000000000) ≤ Real.cos (8913/2048) ∧ Real.cos (8913/2048) ≤ (-1762953663/5000000000)) ∧ ((-4678888157/5000000000) ≤ Real.sin (8913/2048) ∧ Real.sin (8913/2048) ≤ (-9357776313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-206026121/625000000) ≤ Real.cos (8963/2048) ∧ Real.cos (8963/2048) ≤ (-659283587/2000000000)) ∧ ((-2360265197/2500000000) ≤ Real.sin (8963/2048) ∧ Real.sin (8963/2048) ≤ (-9441060787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-306961127/1000000000) ≤ Real.cos (2253/512) ∧ Real.cos (2253/512) ≤ (-3069611269/10000000000)) ∧ ((-2379305133/2500000000) ≤ Real.sin (2253/512) ∧ Real.sin (2253/512) ≤ (-9517220531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-142286439/500000000) ≤ Real.cos (2265/512) ∧ Real.cos (2265/512) ≤ (-2845728779/10000000000)) ∧ ((-9586544097/10000000000) ≤ Real.sin (2265/512) ∧ Real.sin (2265/512) ≤ (-299579503/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((3515617501/5000000000) ≤ Real.cos (405/512) ∧ Real.cos (405/512) ≤ (7031235003/10000000000)) ∧ ((444417343/625000000) ≤ Real.sin (405/512) ∧ Real.sin (405/512) ≤ (7110677489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((3116129949/10000000000) ≤ Real.cos (321/256) ∧ Real.cos (321/256) ≤ (62322599/200000000)) ∧ ((59388069/62500000) ≤ Real.sin (321/256) ∧ Real.sin (321/256) ≤ (9502091041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-2629878227/10000000000) ≤ Real.cos (1881/1024) ∧ Real.cos (1881/1024) ≤ (-1314939113/5000000000)) ∧ ((9647991527/10000000000) ≤ Real.sin (1881/1024) ∧ Real.sin (1881/1024) ≤ (1205998941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-4565606289/10000000000) ≤ Real.cos (1047/512) ∧ Real.cos (1047/512) ≤ (-285350393/625000000)) ∧ ((8896923019/10000000000) ≤ Real.sin (1047/512) ∧ Real.sin (1047/512) ≤ (444846151/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-6055008749/10000000000) ≤ Real.cos (4549/2048) ∧ Real.cos (4549/2048) ≤ (-1513752187/2500000000)) ∧ ((7958446397/10000000000) ≤ Real.sin (4549/2048) ∧ Real.sin (4549/2048) ≤ (3979223199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-7192615589/10000000000) ≤ Real.cos (4861/2048) ∧ Real.cos (4861/2048) ≤ (-1798153897/2500000000)) ∧ ((6947393827/10000000000) ≤ Real.sin (4861/2048) ∧ Real.sin (4861/2048) ≤ (1736848457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-2014486707/2500000000) ≤ Real.cos (321/128) ∧ Real.cos (321/128) ≤ (-8057946827/10000000000)) ∧ ((2960975047/5000000000) ≤ Real.sin (321/128) ∧ Real.sin (321/128) ≤ (1184390019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-4355951517/5000000000) ≤ Real.cos (5383/2048) ∧ Real.cos (5383/2048) ≤ (-8711903033/10000000000)) ∧ ((4909454709/10000000000) ≤ Real.sin (5383/2048) ∧ Real.sin (5383/2048) ≤ (490945471/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-919190537/1000000000) ≤ Real.cos (5605/2048) ∧ Real.cos (5605/2048) ≤ (-9191905369/10000000000)) ∧ ((3938130989/10000000000) ≤ Real.sin (5605/2048) ∧ Real.sin (5605/2048) ≤ (393813099/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-9537968287/10000000000) ≤ Real.cos (5809/2048) ∧ Real.cos (5809/2048) ≤ (-4768984143/5000000000)) ∧ ((3004523417/10000000000) ≤ Real.sin (5809/2048) ∧ Real.sin (5809/2048) ≤ (1502261709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-76345261/78125000) ≤ Real.cos (1499/512) ∧ Real.cos (1499/512) ≤ (-9772193407/10000000000)) ∧ ((1061159273/5000000000) ≤ Real.sin (1499/512) ∧ Real.sin (1499/512) ≤ (2122318547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-9916413509/10000000000) ≤ Real.cos (6169/2048) ∧ Real.cos (6169/2048) ≤ (-2479103377/2500000000)) ∧ ((1290249247/10000000000) ≤ Real.sin (6169/2048) ∧ Real.sin (6169/2048) ≤ (40320289/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-624194601/625000000) ≤ Real.cos (3165/1024) ∧ Real.cos (3165/1024) ≤ (-1997422723/2000000000)) ∧ ((507505301/10000000000) ≤ Real.sin (3165/1024) ∧ Real.sin (3165/1024) ≤ (253752651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-9957439253/10000000000) ≤ Real.cos (6623/2048) ∧ Real.cos (6623/2048) ≤ (-2489359813/2500000000)) ∧ ((-14400483/156250000) ≤ Real.sin (6623/2048) ∧ Real.sin (6623/2048) ≤ (-921630911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-2468968433/2500000000) ≤ Real.cos (6757/2048) ∧ Real.cos (6757/2048) ≤ (-9875873731/10000000000)) ∧ ((-98169139/625000000) ≤ Real.sin (6757/2048) ∧ Real.sin (6757/2048) ≤ (-1570706223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-4880307291/5000000000) ≤ Real.cos (6883/2048) ∧ Real.cos (6883/2048) ≤ (-9760614581/10000000000)) ∧ ((-1087474481/5000000000) ≤ Real.sin (6883/2048) ∧ Real.sin (6883/2048) ≤ (-2174948961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-9616498663/10000000000) ≤ Real.cos (7003/2048) ∧ Real.cos (7003/2048) ≤ (-4808249331/5000000000)) ∧ ((-2742800299/10000000000) ≤ Real.sin (7003/2048) ∧ Real.sin (7003/2048) ≤ (-1371400149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-4630741059/5000000000) ≤ Real.cos (3613/1024) ∧ Real.cos (3613/1024) ≤ (-9261482117/10000000000)) ∧ ((-3771597671/10000000000) ≤ Real.sin (3613/1024) ∧ Real.sin (3613/1024) ≤ (-377159767/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-9058099089/10000000000) ≤ Real.cos (3665/1024) ∧ Real.cos (3665/1024) ≤ (-566131193/625000000)) ∧ ((-423684327/1000000000) ≤ Real.sin (3665/1024) ∧ Real.sin (3665/1024) ≤ (-4236843269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-176855787/200000000) ≤ Real.cos (7429/2048) ∧ Real.cos (7429/2048) ≤ (-8842789349/10000000000)) ∧ ((-4669590617/10000000000) ≤ Real.sin (7429/2048) ∧ Real.sin (7429/2048) ≤ (-583698827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-8616748103/10000000000) ≤ Real.cos (1881/512) ∧ Real.cos (1881/512) ≤ (-4308374051/5000000000)) ∧ ((-507460857/1000000000) ≤ Real.sin (1881/512) ∧ Real.sin (1881/512) ≤ (-5074608569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-1676034221/2000000000) ≤ Real.cos (119/32) ∧ Real.cos (119/32) ≤ (-261880347/312500000)) ∧ ((-5456439523/10000000000) ≤ Real.sin (119/32) ∧ Real.sin (119/32) ≤ (-2728219761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-4069025919/5000000000) ≤ Real.cos (963/256) ∧ Real.cos (963/256) ≤ (-8138051837/10000000000)) ∧ ((-5811377831/10000000000) ≤ Real.sin (963/256) ∧ Real.sin (963/256) ≤ (-581137783/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-1972479501/2500000000) ≤ Real.cos (7789/2048) ∧ Real.cos (7789/2048) ≤ (-7889918003/10000000000)) ∧ ((-384002329/625000000) ≤ Real.sin (7789/2048) ∧ Real.sin (7789/2048) ≤ (-6144037263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-1909414703/2500000000) ≤ Real.cos (7871/2048) ∧ Real.cos (7871/2048) ≤ (-7637658811/10000000000)) ∧ ((-806866701/1250000000) ≤ Real.sin (7871/2048) ∧ Real.sin (7871/2048) ≤ (-6454933607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-7379750757/10000000000) ≤ Real.cos (7951/2048) ∧ Real.cos (7951/2048) ≤ (-1844937689/2500000000)) ∧ ((-6748279691/10000000000) ≤ Real.sin (7951/2048) ∧ Real.sin (7951/2048) ≤ (-674827969/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-7124303023/10000000000) ≤ Real.cos (8027/2048) ∧ Real.cos (8027/2048) ≤ (-3562151511/5000000000)) ∧ ((-1754357191/2500000000) ≤ Real.sin (8027/2048) ∧ Real.sin (8027/2048) ≤ (-7017428763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-6862597859/10000000000) ≤ Real.cos (4051/1024) ∧ Real.cos (4051/1024) ≤ (-3431298929/5000000000)) ∧ ((-3636782597/5000000000) ≤ Real.sin (4051/1024) ∧ Real.sin (4051/1024) ≤ (-7273565193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-165159127/250000000) ≤ Real.cos (8173/2048) ∧ Real.cos (8173/2048) ≤ (-6606365079/10000000000)) ∧ ((-3753529687/5000000000) ≤ Real.sin (8173/2048) ∧ Real.sin (8173/2048) ≤ (-7507059373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-6345967523/10000000000) ≤ Real.cos (8243/2048) ∧ Real.cos (8243/2048) ≤ (-3172983761/5000000000)) ∧ ((-3864217133/5000000000) ≤ Real.sin (8243/2048) ∧ Real.sin (8243/2048) ≤ (-1545686853/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-243436351/400000000) ≤ Real.cos (8311/2048) ∧ Real.cos (8311/2048) ≤ (-3042954387/5000000000)) ∧ ((-7934841801/10000000000) ≤ Real.sin (8311/2048) ∧ Real.sin (8311/2048) ≤ (-39674209/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-364192523/625000000) ≤ Real.cos (8377/2048) ∧ Real.cos (8377/2048) ≤ (-5827080367/10000000000)) ∧ ((-101585197/125000000) ≤ Real.sin (8377/2048) ∧ Real.sin (8377/2048) ≤ (-8126815759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-2785156843/5000000000) ≤ Real.cos (8441/2048) ∧ Real.cos (8441/2048) ≤ (-1114062737/2000000000)) ∧ ((-1038114317/1250000000) ≤ Real.sin (8441/2048) ∧ Real.sin (8441/2048) ≤ (-1660982907/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-1329095357/2500000000) ≤ Real.cos (8503/2048) ∧ Real.cos (8503/2048) ≤ (-5316381427/10000000000)) ∧ ((-1693943193/2000000000) ≤ Real.sin (8503/2048) ∧ Real.sin (8503/2048) ≤ (-2117428991/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-253089443/500000000) ≤ Real.cos (2141/512) ∧ Real.cos (2141/512) ≤ (-5061788859/10000000000)) ∧ ((-539017819/625000000) ≤ Real.sin (2141/512) ∧ Real.sin (2141/512) ≤ (-8624285103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-2405634683/5000000000) ≤ Real.cos (8623/2048) ∧ Real.cos (8623/2048) ≤ (-962253873/2000000000)) ∧ ((-4383254701/5000000000) ≤ Real.sin (8623/2048) ∧ Real.sin (8623/2048) ≤ (-8766509401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-228055149/500000000) ≤ Real.cos (8681/2048) ∧ Real.cos (8681/2048) ≤ (-4561102979/10000000000)) ∧ ((-889923253/1000000000) ≤ Real.sin (8681/2048) ∧ Real.sin (8681/2048) ≤ (-8899232529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-2158044947/5000000000) ≤ Real.cos (8737/2048) ∧ Real.cos (8737/2048) ≤ (-4316089893/10000000000)) ∧ ((-2255151991/2500000000) ≤ Real.sin (8737/2048) ∧ Real.sin (8737/2048) ≤ (-9020607963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-2036155017/5000000000) ≤ Real.cos (1099/256) ∧ Real.cos (1099/256) ≤ (-4072310033/10000000000)) ∧ ((-456662597/500000000) ≤ Real.sin (1099/256) ∧ Real.sin (1099/256) ≤ (-9133251939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-3830104259/10000000000) ≤ Real.cos (4423/1024) ∧ Real.cos (4423/1024) ≤ (-1915052129/5000000000)) ∧ ((-2309360049/2500000000) ≤ Real.sin (4423/1024) ∧ Real.sin (4423/1024) ≤ (-1847488039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-3594350543/10000000000) ≤ Real.cos (4449/1024) ∧ Real.cos (4449/1024) ≤ (-1797175271/5000000000)) ∧ ((-4665850517/5000000000) ≤ Real.sin (4449/1024) ∧ Real.sin (4449/1024) ≤ (-9331701033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-3356279731/10000000000) ≤ Real.cos (4475/1024) ∧ Real.cos (4475/1024) ≤ (-335627973/1000000000)) ∧ ((-4709973099/5000000000) ≤ Real.sin (4475/1024) ∧ Real.sin (4475/1024) ≤ (-9419946197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-1562661611/5000000000) ≤ Real.cos (1125/256) ∧ Real.cos (1125/256) ≤ (-3125323221/10000000000)) ∧ ((-4749535629/5000000000) ≤ Real.sin (1125/256) ∧ Real.sin (1125/256) ≤ (-9499071257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-181073607/625000000) ≤ Real.cos (9049/2048) ∧ Real.cos (9049/2048) ≤ (-2897177711/10000000000)) ∧ ((-1914224243/2000000000) ≤ Real.sin (9049/2048) ∧ Real.sin (9049/2048) ≤ (-4785560607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-666843453/2500000000) ≤ Real.cos (4549/1024) ∧ Real.cos (4549/1024) ≤ (-2667373811/10000000000)) ∧ ((-301177891/312500000) ≤ Real.sin (4549/1024) ∧ Real.sin (4549/1024) ≤ (-9637692511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-1222756667/5000000000) ≤ Real.cos (9145/2048) ∧ Real.cos (9145/2048) ≤ (-2445513333/10000000000)) ∧ ((-969636347/1000000000) ≤ Real.sin (9145/2048) ∧ Real.sin (9145/2048) ≤ (-9696363469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp269 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (65/128) 130 256 (1288675/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((40:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2614763/16777216) :=
  rpow_hi 40 (by norm_num) (129/256) 129 256 (2614763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨49, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1241015627/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4995556771/10000000000) := imul_nn (1241015627/2500000000) (4995556771/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2495457839/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5022386169/10000000000) := imul_nn (2495457839/5000000000) (5022386169/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3741015627/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14995556771/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2495457839/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5022386169/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (450711357/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (460280607/2500000000) := imul_nn (450711357/2500000000) (460280607/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5448642831/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (219290907/400000000) := imul_nn (5448642831/10000000000) (219290907/400000000) hp3 hs3 (by norm_num)
  have hS3 : (523965873/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16836679199/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10439558509/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2626164711/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-41401911/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1486017/2000000000) := imul_px (-41401911/10000000000) (-1486017/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4972825031/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1250006099/2500000000) := imul_nn (4972825031/10000000000) (1250006099/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (669020241/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8414624557/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (770619177/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (387617081/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1161277301/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-560307511/5000000000) := imul_px (-1161277301/10000000000) (-560307511/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4291665477/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4327658531/10000000000) := imul_nn (4291665477/10000000000) (4327658531/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3891057181/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3927158523/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19704049017/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19832341771/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1849393541/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-902642251/5000000000) := imul_px (-1849393541/10000000000) (-902642251/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3614184703/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3655396903/10000000000) := imul_nn (3614184703/10000000000) (3655396903/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13714835183/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1390334959/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (582955843/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11743869337/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1137253619/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2229604037/10000000000) := imul_px (-1137253619/5000000000) (-2229604037/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (374477821/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3039510993/10000000000) := imul_nn (374477821/1250000000) (3039510993/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2288065589/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11673745553/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (822314259/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26527249667/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1265516493/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-9712459/39062500) := imul_px (-1265516493/5000000000) (-9712459/39062500) hp8 hc8 (by norm_num)
  have hi8 : (1224318651/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1246671929/5000000000) := imul_nn (1224318651/5000000000) (1246671929/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8909294959/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9187356049/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2876269359/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1160823741/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2676044181/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-658107297/2500000000) := imul_px (-2676044181/10000000000) (-658107297/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (98524971/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (201532979/1000000000) := imul_nn (98524971/500000000) (201532979/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (3116625389/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6554926861/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3073319301/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6207184663/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2746206391/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2703993993/10000000000) := imul_px (-2746206391/10000000000) (-2703993993/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1553949597/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1598679047/10000000000) := imul_nn (1553949597/10000000000) (1598679047/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3487044387/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (962733217/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32287142607/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16317301181/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2764982001/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-681308523/2500000000) := imul_px (-2764982001/10000000000) (-681308523/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1191303839/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (617172867/5000000000) := imul_nn (1191303839/10000000000) (617172867/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (361031193/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (140712347/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16739223223/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (264601157/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2748322963/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-677806839/2500000000) := imul_px (-2748322963/10000000000) (-677806839/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (174965321/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (915698899/10000000000) := imul_nn (174965321/2000000000) (915698899/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2026260577/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-79276429/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34353273051/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6956929399/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2706732221/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-106886903/400000000) := imul_px (-2706732221/10000000000) (-106886903/400000000) hp13 hc13 (by norm_num)
  have hi13 : (599102773/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (638183877/10000000000) := imul_nn (599102773/10000000000) (638183877/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2366496399/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-851540231/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2184523489/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4427853859/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-529650263/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-261631773/1000000000) := imul_px (-529650263/2000000000) (-261631773/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (14269319/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (393881173/10000000000) := imul_nn (14269319/400000000) (393881173/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7381244113/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1374803777/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35309108799/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7163342409/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2577858479/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-318570623/1250000000) := imul_px (-2577858479/10000000000) (-318570623/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (18178563/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (36109411/2000000000) := imul_nn (18178563/1250000000) (36109411/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-77805489/78125000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9422583869/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35454537303/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (359972591/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-50000829/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2472713021/10000000000) := imul_px (-50000829/200000000) (-2472713021/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-5300877/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-2202417/2500000000) := imul_px (-5300877/1250000000) (-2202417/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-6229572021/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1189529689/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35412130287/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4498556179/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1685023/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1692129/524288) := imul_nn (1685023/524288) (1692129/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1649/512) (3553/524288) (by norm_num) hx17
  have hc17 : (-249351989/250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9963139499/10000000000) := cos_encl2 _ (1649/512) (isub (-249351989/250000000) (-9963139499/10000000000) (imul_py (-623045249/625000000) (-398739803/400000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-669447/1250000000) (669447/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-171567187/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-144541099/2000000000) := sin_encl2 _ (1649/512) (iadd (-171567187/2000000000) (-144541099/2000000000) (imul_py (-790279789/10000000000) (-790261641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33778073/5000000000) (33778073/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1209535533/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-477963839/2000000000) := imul_px (-1209535533/5000000000) (-477963839/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-208055899/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-43338133/2500000000) := imul_px (-208055899/10000000000) (-43338133/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-3719553777/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2857023217/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8801018597/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (358150969/100000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1719017/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1726231/524288) := imul_nn (1719017/524288) (1726231/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6729/2048) (3607/524288) (by norm_num) hx18
  have hc18 : (-2476575207/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9886314117/10000000000) := cos_encl2 _ (6729/2048) (isub (-2476575207/2500000000) (-9886314117/10000000000) (imul_py (-9896424577/10000000000) (-309255949/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-9876251/10000000000) (9876251/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-150362741/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1367422461/10000000000) := sin_encl2 _ (6729/2048) (iadd (-150362741/1000000000) (-1367422461/10000000000) (imul_py (-1435541923/10000000000) (-358876987/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68085487/10000000000) (68085487/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-583734709/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2304063731/10000000000) := imul_px (-583734709/2500000000) (-2304063731/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-354408583/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-159342929/5000000000) := imul_px (-354408583/10000000000) (-159342929/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2151644243/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2073647477/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6969933161/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (17748205521/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1751173/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1758587/524288) := imul_nn (1751173/524288) (1758587/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6855/2048) (3707/524288) (by norm_num) hx19
  have hc19 : (-4901935099/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9774759247/10000000000) := cos_encl2 _ (6855/2048) (isub (-4901935099/5000000000) (-9774759247/10000000000) (imul_py (-9789437073/10000000000) (-2447298093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23093/16000000) (23093/16000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2110520569/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-986018151/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2110520569/10000000000) (-986018151/5000000000) (imul_py (-2041303949/10000000000) (-1020626461/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3460831/500000000) (3460831/500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1124581821/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-443367513/2000000000) := imul_px (-1124581821/5000000000) (-443367513/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-484186963/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-44724213/1000000000) := imul_px (-484186963/10000000000) (-44724213/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9731158793/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18806017381/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (17182739421/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2190573057/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (890823/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (894521/262144) := imul_nn (890823/262144) (894521/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3487/1024) (1849/262144) (by norm_num) hx20
  have hc20 : (-9672755387/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9635747979/10000000000) := cos_encl2 _ (3487/1024) (isub (-9672755387/10000000000) (-9635747979/10000000000) (imul_py (-120679647/125000000) (-4827065803/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-18383627/10000000000) (18383627/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1337227329/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2538198009/10000000000) := sin_encl2 _ (3487/1024) (iadd (-1337227329/5000000000) (-2538198009/10000000000) (imul_py (-2606358751/10000000000) (-651573479/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-68095907/10000000000) (68095907/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2162895273/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-532387749/2500000000) := imul_px (-2162895273/10000000000) (-532387749/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-299013317/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-560955113/10000000000) := imul_px (-299013317/5000000000) (-560955113/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21625212859/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20935568377/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2110465763/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (34488213799/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3621393/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3636719/1048576) := imul_nn (3621393/1048576) (3636719/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (443/128) (7663/1048576) (by norm_num) hx21
  have hc21 : (-9517356129/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2367804103/2500000000) := cos_encl2 _ (443/128) (isub (-9517356129/10000000000) (-2367804103/2500000000) (imul_py (-4747206519/5000000000) (-9494159503/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-22943091/10000000000) (22943091/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3208831213/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-613995383/2000000000) := sin_encl2 _ (443/128) (iadd (-3208831213/10000000000) (-613995383/2000000000) (imul_py (-1569722991/5000000000) (-1569681073/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-69385231/10000000000) (69385231/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-519214673/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-510588357/2500000000) := imul_px (-519214673/2500000000) (-510588357/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-350112411/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-662003443/10000000000) := imul_px (-350112411/5000000000) (-662003443/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23702071551/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4595584361/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (16533613693/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (8456552589/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (459591/131072) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (461497/131072) := imul_nn (459591/131072) (461497/131072) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1799/512) (953/131072) (by norm_num) hx22
  have hc22 : (-4671083897/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4644527507/5000000000) := cos_encl2 _ (1799/512) (isub (-4671083897/5000000000) (-4644527507/5000000000) (imul_py (-9315734523/10000000000) (-1863097657/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-26433271/10000000000) (26433271/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3703264603/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1783851289/5000000000) := sin_encl2 _ (1799/512) (iadd (-3703264603/10000000000) (-1783851289/5000000000) (imul_py (-3635531639/10000000000) (-1817717771/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-16933241/2500000000) (16933241/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-79670331/400000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1956663281/10000000000) := imul_px (-79670331/400000000) (-1956663281/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-31581569/400000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-751507297/10000000000) := imul_px (-31581569/400000000) (-751507297/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12846914913/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12467292543/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (32277688161/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (33074703059/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3729161/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3745015/1048576) := imul_nn (3729161/1048576) (3745015/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7299/2048) (7927/1048576) (by norm_num) hx23
  have hc23 : (-4576090153/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9089940789/10000000000) := cos_encl2 _ (7299/2048) (isub (-4576090153/5000000000) (-9089940789/10000000000) (imul_py (-2280297717/2500000000) (-9120930227/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-15494719/5000000000) (15494719/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-4168207407/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4030181943/10000000000) := sin_encl2 _ (7299/2048) (iadd (-4168207407/10000000000) (-4030181943/10000000000) (imul_py (-1024813311/2500000000) (-2049568053/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-68954163/10000000000) (68954163/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-238545369/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1872309187/10000000000) := imul_px (-238545369/1250000000) (-1872309187/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-869131981/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-830120553/10000000000) := imul_px (-869131981/10000000000) (-830120553/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13801096389/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26806894273/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1570427809/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (16122291253/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1890113/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1898175/524288) := imul_nn (1890113/524288) (1898175/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7399/2048) (4031/524288) (by norm_num) hx24
  have hc24 : (-2236285729/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8875074521/10000000000) := cos_encl2 _ (7399/2048) (isub (-2236285729/2500000000) (-8875074521/10000000000) (imul_py (-4455120199/5000000000) (-8909977039/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-17451259/5000000000) (17451259/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2304033901/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-223546023/500000000) := sin_encl2 _ (7399/2048) (iadd (-2304033901/5000000000) (-223546023/500000000) (imul_py (-4539561219/10000000000) (-4539427043/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-68506583/10000000000) (68506583/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-365184157/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1789264883/10000000000) := imul_px (-365184157/2000000000) (-1789264883/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-188123697/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-450681341/5000000000) := imul_px (-188123697/2000000000) (-450681341/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29428113563/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7149039789/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6093587539/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1958951239/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3828783/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3845073/1048576) := imul_nn (3828783/1048576) (3845073/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3747/1024) (8145/1048576) (by norm_num) hx25
  have hc25 : (-2182147337/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-540716289/625000000) := cos_encl2 _ (3747/1024) (isub (-2182147337/2500000000) (-540716289/625000000) (imul_py (-8690156071/10000000000) (-8689893901/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-38433277/10000000000) (38433277/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5015349081/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4880195153/10000000000) := sin_encl2 _ (3747/1024) (iadd (-5015349081/10000000000) (-4880195153/10000000000) (imul_py (-154620211/312500000) (-2473848741/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67502329/10000000000) (67502329/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1745719327/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-170867061/1000000000) := imul_px (-1745719327/10000000000) (-170867061/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-501535327/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-120480321/1250000000) := imul_px (-501535327/5000000000) (-120480321/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (-3117383289/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15152414883/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29464867041/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3797422157/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3875435/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3891605/1048576) := imul_nn (3875435/1048576) (3891605/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7585/2048) (8085/1048576) (by norm_num) hx26
  have hc26 : (-8502889327/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-263139381/312500000) := cos_encl2 _ (7585/2048) (isub (-8502889327/10000000000) (-263139381/312500000) (imul_py (-4230900263/5000000000) (-8461548993/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-41088801/10000000000) (41088801/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5394215343/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5263568239/10000000000) := sin_encl2 _ (7585/2048) (iadd (-5394215343/10000000000) (-5263568239/10000000000) (imul_py (-1065794199/2000000000) (-5328812587/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-16311087/2500000000) (16311087/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-104222183/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-65220109/400000000) := imul_px (-104222183/625000000) (-65220109/400000000) hp26 hc26 (by norm_num)
  have hi26 : (-528946693/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1019215359/10000000000) := imul_px (-528946693/5000000000) (-1019215359/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16420693909/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31935332491/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5681394731/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (29360161897/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1960163/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1968413/524288) := imul_nn (1960163/524288) (1968413/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7673/2048) (4125/524288) (by norm_num) hx27
  have hc27 : (-4134914921/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2045019591/2500000000) := cos_encl2 _ (7673/2048) (isub (-4134914921/5000000000) (-2045019591/2500000000) (imul_py (-514067587/625000000) (-4112413407/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-894969/200000000) (894969/200000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-2876123399/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-351415247/625000000) := sin_encl2 _ (7673/2048) (iadd (-2876123399/5000000000) (-351415247/625000000) (imul_py (-2843766697/5000000000) (-1421839339/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-16178351/2500000000) (16178351/2500000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1591530617/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1554117843/10000000000) := imul_px (-1591530617/10000000000) (-1554117843/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1107021193/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-213647129/2000000000) := imul_px (-1107021193/10000000000) (-213647129/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-6886583687/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16744725167/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (13649976231/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (7072981563/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (990801/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (994991/262144) := imul_nn (990801/262144) (994991/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7757/2048) (2095/262144) (by norm_num) hx28
  have hc28 : (-4016531127/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-79365859/100000000) := cos_encl2 _ (7757/2048) (isub (-4016531127/5000000000) (-79365859/100000000) (imul_py (-319398063/400000000) (-7984696579/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-48110679/10000000000) (48110679/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1216765277/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1489001503/2500000000) := sin_encl2 _ (7757/2048) (iadd (-1216765277/2000000000) (-1489001503/2500000000) (imul_py (-3010006161/5000000000) (-240792803/400000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-63814063/10000000000) (63814063/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-379526781/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1480476129/10000000000) := imul_px (-379526781/2500000000) (-1480476129/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-574867957/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1111022401/10000000000) := imul_px (-574867957/5000000000) (-1111022401/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35951025559/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34969926463/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (6537554137/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (27180903851/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4005259/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4021877/1048576) := imul_nn (4005259/1048576) (4021877/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7839/2048) (8309/1048576) (by norm_num) hx29
  have hc29 : (-7787778291/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-960892531/1250000000) := cos_encl2 _ (7839/2048) (isub (-7787778291/10000000000) (-960892531/1250000000) (imul_py (-7737580733/10000000000) (-3868668903/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-25098779/5000000000) (25098779/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6396125313/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6273300011/10000000000) := sin_encl2 _ (7839/2048) (iadd (-6396125313/10000000000) (-6273300011/10000000000) (imul_py (-1266962421/2000000000) (-6334613219/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7664151/1250000000) (7664151/1250000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-723077573/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-70440597/500000000) := imul_px (-723077573/5000000000) (-70440597/500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1187731493/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-574849663/5000000000) := imul_px (-1187731493/10000000000) (-574849663/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-7479436141/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36378738403/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4992497011/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1041248181/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2022825/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2031191/524288) := imul_nn (2022825/524288) (2031191/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (3959/1024) (4183/524288) (by norm_num) hx30
  have hc30 : (-7540410029/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1858600399/2500000000) := cos_encl2 _ (3959/1024) (isub (-7540410029/10000000000) (-1858600399/2500000000) (imul_py (-7487524969/10000000000) (-58494427/78125000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-2644253/500000000) (2644253/500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1337647113/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1313709413/2000000000) := sin_encl2 _ (3959/1024) (iadd (-1337647113/2000000000) (-1313709413/2000000000) (imul_py (-6628496801/10000000000) (-6628285829/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14934691/2500000000) (14934691/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1376685323/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-669707239/5000000000) := imul_px (-1376685323/10000000000) (-669707239/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1221100139/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1183418319/10000000000) := imul_px (-1221100139/10000000000) (-1183418319/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9693466507/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37718152881/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (5935346229/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (12423893103/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4084323/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4101533/1048576) := imul_nn (4084323/1048576) (4101533/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (3997/1024) (8605/1048576) (by norm_num) hx31
  have hc31 : (-7293085191/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1794891327/2500000000) := cos_encl2 _ (3997/1024) (isub (-7293085191/10000000000) (-1794891327/2500000000) (imul_py (-1809111771/2500000000) (-1447240683/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-56638107/10000000000) (56638107/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-6961111803/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1368421903/2000000000) := sin_encl2 _ (3997/1024) (iadd (-6961111803/10000000000) (-1368421903/2000000000) (imul_py (-3450863429/5000000000) (-345074723/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-11876989/2000000000) (11876989/2000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1309877661/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-636152563/5000000000) := imul_px (-1309877661/10000000000) (-636152563/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1953521/15625000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-121250391/1000000000) := imul_px (-1953521/15625000) (-121250391/1000000000) hp31 hs31 (by norm_num)
  have hS31 : (-40083743689/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38990458007/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (5622782869/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2954410287/1250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4122179/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4139453/1048576) := imul_nn (4122179/1048576) (4139453/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2017/512) (8637/1048576) (by norm_num) hx32
  have hc32 : (-880170507/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1730799357/2500000000) := cos_encl2 _ (2017/512) (isub (-880170507/1250000000) (-1730799357/2500000000) (imul_py (-279295967/400000000) (-6982162309/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-58964881/10000000000) (58964881/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7216151483/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3550441099/5000000000) := sin_encl2 _ (2017/512) (iadd (-7216151483/10000000000) (-3550441099/5000000000) (imul_py (-7158638263/10000000000) (-3579197709/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-2875661/500000000) (2875661/500000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-155593749/1250000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1207401723/10000000000) := imul_px (-155593749/1250000000) (-1207401723/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-637824179/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1238389847/10000000000) := imul_px (-637824179/5000000000) (-1238389847/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-41328493681/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4019785973/1000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (10607741559/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (22396892449/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (1039755/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1044085/262144) := imul_nn (1039755/262144) (1044085/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2035/512) (2165/262144) (by norm_num) hx33
  have hc33 : (-3393788939/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1333024781/2000000000) := cos_encl2 _ (2035/512) (isub (-3393788939/5000000000) (-1333024781/2000000000) (imul_py (-840808199/1250000000) (-6726236191/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-30556143/5000000000) (30556143/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-745519189/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7343834199/10000000000) := sin_encl2 _ (2035/512) (iadd (-745519189/1000000000) (-7343834199/10000000000) (imul_py (-924954903/1250000000) (-1479877373/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-27776333/5000000000) (27776333/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-236313337/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1144509043/10000000000) := imul_px (-236313337/2000000000) (-1144509043/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1297783469/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1261054523/10000000000) := imul_px (-1297783469/10000000000) (-1261054523/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21255030183/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41342368773/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (19917699649/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (10567918963/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4194153/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4211863/1048576) := imul_nn (4194153/1048576) (4211863/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8209/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-163443939/250000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6408794059/10000000000) := cos_encl2 _ (8209/2048) (isub (-163443939/250000000) (-6408794059/10000000000) (imul_py (-3236695611/5000000000) (-6473160397/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-32183169/5000000000) (32183169/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-3838343767/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7567082943/10000000000) := sin_encl2 _ (8209/2048) (iadd (-3838343767/5000000000) (-7567082943/10000000000) (imul_py (-7622021129/10000000000) (-1905437337/2500000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-10933281/2000000000) (10933281/2000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-1121217027/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1084061997/10000000000) := imul_px (-1121217027/10000000000) (-1084061997/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-263308411/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-63999459/500000000) := imul_px (-263308411/2000000000) (-63999459/500000000) hp34 hs34 (by norm_num)
  have hS34 : (-43631277393/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-4242643077/1000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9300578797/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (9927924373/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4229009/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4246639/1048576) := imul_nn (4229009/1048576) (4246639/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8277/2048) (8815/1048576) (by norm_num) hx35
  have hc35 : (-628264167/1000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1230145667/2000000000) := cos_encl2 _ (8277/2048) (isub (-628264167/1000000000) (-1230145667/2000000000) (imul_py (-6216794841/10000000000) (-1554143791/2500000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-65846829/10000000000) (65846829/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1576995951/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1945044569/2500000000) := sin_encl2 _ (8277/2048) (iadd (-1576995951/2000000000) (-1945044569/2500000000) (imul_py (-1958179351/2500000000) (-7832440627/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-52262351/10000000000) (52262351/10000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-212392271/2000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1025322781/10000000000) := imul_px (-212392271/2000000000) (-1025322781/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1332806203/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-324237781/2500000000) := imul_px (-1332806203/10000000000) (-324237781/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-11173309687/2500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43451753551/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (17268351391/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (9279448811/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4262075/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4280133/1048576) := imul_nn (4262075/1048576) (4280133/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4171/1024) (9029/1048576) (by norm_num) hx36
  have hc36 : (-94284669/156250000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-736972181/1250000000) := cos_encl2 _ (4171/1024) (isub (-94284669/156250000) (-736972181/1250000000) (imul_py (-5965108703/10000000000) (-5964887561/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-69110113/10000000000) (69110113/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8077413887/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-7974388513/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8077413887/10000000000) (-7974388513/10000000000) (imul_py (-8026049973/10000000000) (-8025752427/10000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-25681957/5000000000) (25681957/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-125712997/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-968969459/10000000000) := imul_px (-125712997/1250000000) (-968969459/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-336559193/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1310588637/10000000000) := imul_px (-336559193/2500000000) (-1310588637/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11424735681/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-4442072301/1000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (15922114619/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (3449661797/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (2147443/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2156429/524288) := imul_nn (2147443/524288) (2156429/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4203/1024) (4493/524288) (by norm_num) hx37
  have hc37 : (-1156353533/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2820434353/5000000000) := cos_encl2 _ (4203/1024) (isub (-1156353533/2000000000) (-2820434353/5000000000) (imul_py (-713927881/1250000000) (-5711213323/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-70344617/10000000000) (70344617/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8257455913/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8159263931/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8257455913/10000000000) (-8159263931/10000000000) (imul_py (-8208510631/10000000000) (-8208209213/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-24472641/5000000000) (24472641/5000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-950517673/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-914363731/10000000000) := imul_px (-950517673/10000000000) (-914363731/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1357518709/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1322586183/10000000000) := imul_px (-1357518709/10000000000) (-1322586183/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-46649460397/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-45335086741/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1456459591/1000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (7962861401/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2163261/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2172355/524288) := imul_nn (2163261/524288) (2172355/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2117/512) (4547/524288) (by norm_num) hx38
  have hc38 : (-2766500467/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2693741021/5000000000) := cos_encl2 _ (2117/512) (isub (-2766500467/5000000000) (-2693741021/5000000000) (imul_py (-1092068833/2000000000) (-5460138811/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-72656769/10000000000) (72656769/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-168499669/200000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8329956373/10000000000) := sin_encl2 _ (2117/512) (iadd (-168499669/200000000) (-8329956373/10000000000) (imul_py (-1675525489/2000000000) (-4188656189/5000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-9471201/2000000000) (9471201/2000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-897571993/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-5385209/62500000) := imul_px (-897571993/10000000000) (-5385209/62500000) hp38 hc38 (by norm_num)
  have hi38 : (-683356941/5000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1332230699/10000000000) := imul_px (-683356941/5000000000) (-1332230699/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-4754703239/1000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-46196720181/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3299470507/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (14593492103/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4357727/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4375969/1048576) := imul_nn (4357727/1048576) (4375969/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8529/2048) (9121/1048576) (by norm_num) hx39
  have hc39 : (-5282684857/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2566989257/5000000000) := cos_encl2 _ (8529/2048) (isub (-5282684857/10000000000) (-2566989257/5000000000) (imul_py (-40690861/78125000) (-5208233163/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-74254649/10000000000) (74254649/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1072728761/1250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1061362057/1250000000) := sin_encl2 _ (8529/2048) (iadd (-1072728761/1250000000) (-1061362057/1250000000) (imul_py (-2134131187/2500000000) (-2134050449/2500000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-2265267/500000000) (2265267/500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-422953661/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-810412723/10000000000) := imul_px (-422953661/5000000000) (-810412723/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-42943557/312500000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-335077879/2500000000) := imul_px (-42943557/312500000) (-335077879/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-756139683/156250000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-5875891613/1250000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2955922051/2500000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (13253180587/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2193921/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2203135/524288) := imul_nn (2193921/524288) (2203135/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (2147/512) (4607/524288) (by norm_num) hx40
  have hc40 : (-5036676721/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-305242957/625000000) := cos_encl2 _ (2147/512) (isub (-5036676721/10000000000) (-305242957/625000000) (imul_py (-496037777/1000000000) (-4960186263/10000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-76298951/10000000000) (76298951/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-8726597019/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2159771643/2500000000) := sin_encl2 _ (2147/512) (iadd (-8726597019/10000000000) (-2159771643/2500000000) (imul_py (-8683009409/10000000000) (-4341337091/5000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-4358761/1000000000) (4358761/1000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-24886537/312500000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-380581123/5000000000) := imul_px (-24886537/312500000) (-380581123/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-689898651/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-336604129/2500000000) := imul_px (-689898651/5000000000) (-336604129/2500000000) hp40 hs40 (by norm_num)
  have hS40 : (-1537165903/312500000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-955365903/200000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (5221945451/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (11906764071/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4417013/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4435467/1048576) := imul_nn (4417013/1048576) (4435467/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8645/2048) (9227/1048576) (by norm_num) hx41
  have hc41 : (-149825431/312500000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-231952389/500000000) := cos_encl2 _ (8645/2048) (isub (-149825431/312500000) (-231952389/500000000) (imul_py (-943364419/2000000000) (-4716639477/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-77591697/10000000000) (77591697/10000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-8859192093/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-8775838853/10000000000) := sin_encl2 _ (8645/2048) (iadd (-8859192093/10000000000) (-8775838853/10000000000) (imul_py (-8817686167/10000000000) (-8817344779/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-20752963/5000000000) (20752963/5000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-187190557/2500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-178515737/2500000000) := imul_px (-187190557/2500000000) (-178515737/2500000000) hp41 hc41 (by norm_num)
  have hi41 : (-691787223/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1350816301/10000000000) := imul_px (-691787223/5000000000) (-1350816301/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-12484517781/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-24241179049/5000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1132539557/1250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1055594777/1000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4445575/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4464249/1048576) := imul_nn (4445575/1048576) (4464249/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8701/2048) (9337/1048576) (by norm_num) hx42
  have hc42 : (-4553615977/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2197083631/5000000000) := cos_encl2 _ (8701/2048) (isub (-4553615977/10000000000) (-2197083631/5000000000) (imul_py (-894796061/2000000000) (-2236901467/5000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-9954459/1250000000) (9954459/1250000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-1122898483/1250000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4451578287/5000000000) := sin_encl2 _ (8701/2048) (iadd (-1122898483/1250000000) (-4451578287/5000000000) (imul_py (-4471674749/5000000000) (-447149747/500000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-19919183/5000000000) (19919183/5000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-702638843/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-167051637/2500000000) := imul_px (-702638843/10000000000) (-167051637/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-1386137249/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1353873707/10000000000) := imul_px (-1386137249/10000000000) (-1353873707/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-50640709967/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-24575282323/5000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (7674179207/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (9202074063/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (2236895/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2246177/524288) := imul_nn (2236895/524288) (2246177/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (2189/512) (4641/524288) (by norm_num) hx43
  have hc43 : (-4312419551/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4151850781/10000000000) := cos_encl2 _ (2189/512) (isub (-4312419551/10000000000) (-4151850781/10000000000) (imul_py (-2116109037/5000000000) (-2116026129/5000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-80201477/10000000000) (80201477/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-454886233/500000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1804488491/2000000000) := sin_encl2 _ (2189/512) (iadd (-454886233/500000000) (-1804488491/2000000000) (imul_py (-2265065261/2500000000) (-9059906071/10000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-585369/156250000) (585369/156250000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-657638471/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-623916373/10000000000) := imul_px (-657638471/10000000000) (-623916373/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-277478277/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-677920507/5000000000) := imul_px (-277478277/2000000000) (-677920507/5000000000) hp43 hs43 (by norm_num)
  have hS43 : (-25649174219/5000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-49774481019/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (3143393911/5000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (7846233049/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4501211/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4520229/1048576) := imul_nn (4501211/1048576) (4520229/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4405/1024) (9509/1048576) (by norm_num) hx44
  have hc44 : (-1018756807/2500000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-781714149/2000000000) := cos_encl2 _ (4405/1024) (isub (-1018756807/2500000000) (-781714149/2000000000) (imul_py (-1995940529/5000000000) (-798343383/2000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-8314617/1000000000) (8314617/1000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4602445419/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9132113171/10000000000) := sin_encl2 _ (4405/1024) (iadd (-4602445419/5000000000) (-9132113171/10000000000) (imul_py (-2292172627/2500000000) (-9168313501/10000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-3620033/1000000000) (3620033/1000000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-614334083/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-116118491/2000000000) := imul_px (-614334083/10000000000) (-116118491/2000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1387690891/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-678257649/5000000000) := imul_px (-1387690891/10000000000) (-678257649/5000000000) hp44 hs44 (by norm_num)
  have hS44 : (-51912682521/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-25177536737/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (4899096931/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (6489717751/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (2263971/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2273373/524288) := imul_nn (2263971/524288) (2273373/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4431/1024) (4701/524288) (by norm_num) hx45
  have hc45 : (-768182677/2000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-28707631/78125000) := cos_encl2 _ (4431/1024) (isub (-768182677/2000000000) (-28707631/78125000) (imul_py (-3757820607/10000000000) (-1878834773/5000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-41546389/5000000000) (41546389/5000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4650387487/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9233013857/10000000000) := sin_encl2 _ (4431/1024) (iadd (-4650387487/5000000000) (-9233013857/10000000000) (imul_py (-4633540339/5000000000) (-9266708153/10000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-4211787/1250000000) (4211787/1250000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-572570089/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-539687999/10000000000) := imul_px (-572570089/10000000000) (-539687999/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-27729579/200000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-169507507/1250000000) := imul_px (-27729579/200000000) (-169507507/1250000000) hp45 hs45 (by norm_num)
  have hS45 : (-5248525261/1000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-50894761473/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (3512617981/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (1026731539/2000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4554007/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4572905/1048576) := imul_nn (4554007/1048576) (4572905/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (8913/2048) (9449/1048576) (by norm_num) hx46
  have hc46 : (-902558191/2500000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-3441438731/10000000000) := cos_encl2 _ (8913/2048) (isub (-902558191/2500000000) (-3441438731/10000000000) (imul_py (-3525907327/10000000000) (-440720521/1250000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-84325437/10000000000) (84325437/10000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9389549213/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-4662811737/5000000000) := sin_encl2 _ (8913/2048) (iadd (-9389549213/10000000000) (-4662811737/5000000000) (imul_py (-4678888157/5000000000) (-9357396373/10000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-31772899/10000000000) (31772899/10000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-532300309/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-499879719/10000000000) := imul_px (-532300309/10000000000) (-499879719/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1384414877/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-677287961/5000000000) := imul_px (-1384414877/10000000000) (-677287961/5000000000) hp46 hs46 (by norm_num)
  have hS46 : (-53017552919/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-6424330149/1250000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (66506347/312500000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (3779081773/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (71555/16384) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (71853/16384) := imul_nn (71555/16384) (71853/16384) hT hL47 (by norm_num)
  have hd47 := dtrig _ (8963/2048) (149/16384) (by norm_num) hx47
  have hc47 : (-3382277193/10000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1605211181/5000000000) := cos_encl2 _ (8963/2048) (isub (-3382277193/10000000000) (-1605211181/5000000000) (imul_py (-206026121/625000000) (-3296281619/10000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-85859257/10000000000) (85859257/10000000000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-9471039199/10000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9410691963/10000000000) := sin_encl2 _ (8963/2048) (iadd (-9471039199/10000000000) (-9410691963/10000000000) (imul_py (-2360265197/2500000000) (-4720335187/5000000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-29978411/10000000000) (29978411/10000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-98671269/2000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-5766219/125000000) := imul_px (-98671269/2000000000) (-5766219/125000000) hp47 hc47 (by norm_num)
  have hi47 : (-1381494481/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-54087947/400000000) := imul_px (-1381494481/10000000000) (-54087947/400000000) hp47 hs47 (by norm_num)
  have hS47 : (-3344431829/625000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-6481992339/1250000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (746708623/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (1213441549/5000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (2302275/524288) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (2311869/524288) := imul_nn (2302275/524288) (2311869/524288) hT hL48 (by norm_num)
  have hd48 := dtrig _ (2253/512) (4797/524288) (by norm_num) hx48
  have hc48 : (-3156689569/10000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-745601121/2500000000) := cos_encl2 _ (2253/512) (isub (-3156689569/10000000000) (-745601121/2500000000) (imul_py (-306961127/1000000000) (-3069482783/10000000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-87078299/10000000000) (87078299/10000000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9545306099/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-47443683/50000000) := sin_encl2 _ (2253/512) (iadd (-9545306099/10000000000) (-47443683/50000000) (imul_py (-2379305133/2500000000) (-9516822167/10000000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-28085567/10000000000) (28085567/10000000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-113907339/2500000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-106003009/2500000000) := imul_px (-113907339/2500000000) (-106003009/2500000000) hp48 hc48 (by norm_num)
  have hi48 : (-68887383/500000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1349025107/10000000000) := imul_px (-68887383/500000000) (-1349025107/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-2698326931/500000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-13069987687/2500000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-631039037/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (1077857991/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (2314537/524288) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (2324183/524288) := imul_nn (2314537/524288) (2324183/524288) hT hL49 (by norm_num)
  have hd49 := dtrig _ (2265/512) (4823/524288) (by norm_num) hx49
  have hc49 : (-586783353/2000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-551484077/2000000000) := cos_encl2 _ (2265/512) (isub (-586783353/2000000000) (-551484077/2000000000) (imul_py (-142286439/500000000) (-284560837/1000000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-17637597/2000000000) (17637597/2000000000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-4806361181/5000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-2389990051/2500000000) := sin_encl2 _ (2265/512) (iadd (-4806361181/5000000000) (-2389990051/2500000000) (imul_py (-9586544097/10000000000) (-9586138469/10000000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-5235653/2000000000) (5235653/2000000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-419131467/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-193986801/5000000000) := imul_px (-419131467/10000000000) (-193986801/5000000000) hp49 hc49 (by norm_num)
  have hi49 : (-1373247689/10000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-1345102189/10000000000) := imul_px (-1373247689/10000000000) (-1345102189/10000000000) hp49 hs49 (by norm_num)
  have hS49 : (-54385670087/10000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-1053358487/200000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-1002143363/5000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-133622099/5000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have e1 := imul_nx (5225645619/2000000000) (6798208761/2500000000) hM hS49 (by norm_num)
  have e2 := imul_px (-2283007849/10000000000) (-303155137/10000000000) hT hI49 (by norm_num)
  have e3 := icmul (-20537441883/10000000000) (-9505353249/5000000000) (((49:ℕ)):ℝ) (by positivity) hr49 (by norm_num)
  have hPR : (3307778363/10000000000) ≤ PRe 49 σ t ∧ PRe 49 σ t ≤ (7878973409/10000000000) := iadd (3307778363/10000000000) (7878973409/10000000000) (iadd (11922610123/5000000000) (26889679907/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30974338667/5000000000) (-14936294171/2500000000) hT hS49 (by norm_num)
  have f2 := imul_nx (1035767/78125000) (1002143363/10000000000) hM hI49 (by norm_num)
  have f3 := icmul (-67289136761/10000000000) (-65910007261/10000000000) (((49:ℕ)):ℝ) (by positivity) hi49 (by norm_num)
  have hPI : (739796641/2500000000) ≤ PIm 49 σ t ∧ PIm 49 σ t ≤ (7411381901/10000000000) := isub (739796641/2500000000) (7411381901/10000000000) (isub (-62950820697/10000000000) (-2993887743/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3307778363/10000000000)^2 ≤ PRe 49 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (739796641/2500000000)^2 ≤ PIm 49 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 49 σ t (1/2) (129/256) (729/640) (599187/4194304) (3307778363/10000000000) (739796641/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp49.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨39, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp144 rp145 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4950639923/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4982048923/10000000000) := imul_nn (4950639923/10000000000) (4982048923/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4977420483/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2504402887/5000000000) := imul_nn (4977420483/10000000000) (2504402887/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14950639923/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14982048923/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4977420483/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2504402887/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp146 rp147 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (897562657/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (458309537/2500000000) := imul_nn (897562657/5000000000) (458309537/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1356327687/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (682349477/1250000000) := imul_nn (1356327687/2500000000) (682349477/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (16745765237/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16815287071/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10402731231/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1046760159/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp148 rp149 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-41178319/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-7389959/10000000000) := imul_px (-41178319/10000000000) (-7389959/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4945969291/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4973021579/10000000000) := imul_nn (4945969291/10000000000) (4973021579/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8352293459/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2100987139/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7674350261/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15440623169/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-230799863/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-556796033/5000000000) := imul_px (-230799863/2000000000) (-556796033/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4264769373/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4300536123/10000000000) := imul_nn (4264769373/10000000000) (4300536123/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15550587603/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7847152523/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3922693979/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4935289823/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp152 rp153 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-918247371/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1792693289/10000000000) := imul_px (-918247371/5000000000) (-1792693289/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3588977059/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (725980387/2000000000) := imul_nn (3588977059/10000000000) (725980387/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (13714092861/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13901611757/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11601223477/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23371061227/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-112864189/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-276590091/1250000000) := imul_px (-112864189/500000000) (-276590091/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (594627439/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3016494627/10000000000) := imul_nn (594627439/2000000000) (3016494627/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11456809081/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11688891029/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26175584149/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13193777927/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp156 rp157 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-627639339/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-616568627/2500000000) := imul_px (-627639339/2500000000) (-616568627/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (607206931/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1236586563/5000000000) := imul_nn (607206931/2500000000) (1236586563/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (357850069/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9222616521/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28604411873/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1443036449/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1326587047/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1304966041/5000000000) := imul_px (-1326587047/5000000000) (-1304966041/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (976829629/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (24976329/125000000) := imul_nn (976829629/5000000000) (24976329/125000000) hp9 hs9 (by norm_num)
  have hS9 : (6293077631/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6612684439/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30558071131/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (308588353/100000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp160 rp161 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1360808369/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-669945397/2500000000) := imul_px (-1360808369/5000000000) (-669945397/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (192504381/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (396091101/2500000000) := imul_nn (192504381/1250000000) (396091101/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3571460893/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3932902851/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32098106179/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4055399963/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-342400551/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-674956533/2500000000) := imul_px (-342400551/1250000000) (-674956533/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (23603941/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (611419039/5000000000) := imul_nn (23603941/200000000) (611419039/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (166451297/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1233076719/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33278303229/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16833018891/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-680443683/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2685037477/10000000000) := imul_px (-680443683/2500000000) (-2685037477/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (866375967/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (906853437/10000000000) := imul_nn (866375967/10000000000) (906853437/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1889518247/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-725980379/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8536169799/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34572891219/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp166 rp167 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1339873939/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2645533049/10000000000) := imul_px (-1339873939/5000000000) (-2645533049/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (296565087/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (315910801/5000000000) := imul_nn (296565087/5000000000) (315910801/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-36554129/80000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4097493807/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3473780937/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35204712821/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-131054569/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2589484903/10000000000) := imul_px (-131054569/500000000) (-2589484903/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (353074339/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (389841607/10000000000) := imul_nn (353074339/10000000000) (389841607/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1438071501/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-668697871/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35090883709/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8898638607/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-318841621/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2521747303/10000000000) := imul_px (-318841621/1250000000) (-2521747303/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (14389821/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (178647249/10000000000) := imul_nn (14389821/1000000000) (178647249/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9741090473/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9208726013/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35234781919/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35773201677/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp172 rp173 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2473111637/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1223038279/5000000000) := imul_px (-2473111637/10000000000) (-1223038279/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-20975109/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-8714769/10000000000) := imul_px (-20975109/5000000000) (-8714769/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1221420211/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11654802571/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35192831701/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8941121727/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp174 rp175 h1 h2
  have hx17 : (1685023/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1692129/524288) := imul_nn (1685023/524288) (1692129/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1649/512) (3553/524288) (by norm_num) hx17
  have hc17 : (-249351989/250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9963139499/10000000000) := cos_encl2 _ (1649/512) (isub (-249351989/250000000) (-9963139499/10000000000) (imul_py (-623045249/625000000) (-398739803/400000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-669447/1250000000) (669447/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-171567187/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-144541099/2000000000) := sin_encl2 _ (1649/512) (iadd (-171567187/2000000000) (-144541099/2000000000) (imul_py (-790279789/10000000000) (-790261641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33778073/5000000000) (33778073/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1196223159/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2363516417/10000000000) := imul_px (-1196223159/5000000000) (-2363516417/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-205765997/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-171444583/10000000000) := imul_px (-205765997/10000000000) (-171444583/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3651662107/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3504579747/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (4373383213/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1423721693/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp176 rp177 h1 h2
  have hx18 : (1719017/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1726231/524288) := imul_nn (1719017/524288) (1726231/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6729/2048) (3607/524288) (by norm_num) hx18
  have hc18 : (-2476575207/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9886314117/10000000000) := cos_encl2 _ (6729/2048) (isub (-2476575207/2500000000) (-9886314117/10000000000) (imul_py (-9896424577/10000000000) (-309255949/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-9876251/10000000000) (9876251/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-150362741/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1367422461/10000000000) := sin_encl2 _ (6729/2048) (iadd (-150362741/1000000000) (-1367422461/10000000000) (imul_py (-1435541923/10000000000) (-358876987/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68085487/10000000000) (68085487/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-461744941/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1139097973/5000000000) := imul_px (-461744941/2000000000) (-1139097973/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-43803709/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-315107963/10000000000) := imul_px (-43803709/1250000000) (-315107963/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16915373133/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8148257467/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (270598719/78125000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (17638967181/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp178 rp179 h1 h2
  have hx19 : (1751173/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1758587/524288) := imul_nn (1751173/524288) (1758587/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6855/2048) (3707/524288) (by norm_num) hx19
  have hc19 : (-4901935099/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9774759247/10000000000) := cos_encl2 _ (6855/2048) (isub (-4901935099/5000000000) (-9774759247/10000000000) (imul_py (-9789437073/10000000000) (-2447298093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23093/16000000) (23093/16000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2110520569/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-986018151/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2110520569/10000000000) (-986018151/5000000000) (imul_py (-2041303949/10000000000) (-1020626461/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3460831/500000000) (3460831/500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-111172131/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-87659439/400000000) := imul_px (-111172131/500000000) (-87659439/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-478649889/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-442127503/10000000000) := imul_px (-478649889/10000000000) (-442127503/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19138815753/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18488000909/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (34157986143/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34835806859/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp180 rp181 h1 h2
  have hx20 : (890823/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (894521/262144) := imul_nn (890823/262144) (894521/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3487/1024) (1849/262144) (by norm_num) hx20
  have hc20 : (-9672755387/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9635747979/10000000000) := cos_encl2 _ (3487/1024) (isub (-9672755387/10000000000) (-9635747979/10000000000) (imul_py (-120679647/125000000) (-4827065803/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-18383627/10000000000) (18383627/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1337227329/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2538198009/10000000000) := sin_encl2 _ (3487/1024) (iadd (-1337227329/5000000000) (-2538198009/10000000000) (imul_py (-2606358751/10000000000) (-651573479/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-68095907/10000000000) (68095907/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-267216589/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2104775893/10000000000) := imul_px (-267216589/1250000000) (-2104775893/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-591069347/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-110885797/2000000000) := imul_px (-591069347/10000000000) (-110885797/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4255309693/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10296388401/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8391729199/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (17140688937/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp182 rp183 h1 h2
  have hx21 : (3621393/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3636719/1048576) := imul_nn (3621393/1048576) (3636719/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (443/128) (7663/1048576) (by norm_num) hx21
  have hc21 : (-9517356129/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2367804103/2500000000) := cos_encl2 _ (443/128) (isub (-9517356129/10000000000) (-2367804103/2500000000) (imul_py (-4747206519/5000000000) (-9494159503/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-22943091/10000000000) (22943091/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3208831213/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-613995383/2000000000) := sin_encl2 _ (443/128) (iadd (-3208831213/10000000000) (-613995383/2000000000) (imul_py (-1569722991/5000000000) (-1569681073/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-69385231/10000000000) (69385231/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1026152869/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-100910399/500000000) := imul_px (-1026152869/5000000000) (-100910399/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-691946653/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-163544249/2500000000) := imul_px (-691946653/10000000000) (-163544249/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23328854203/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11305492391/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (32874970143/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (16813600439/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp184 rp185 h1 h2
  have hx22 : (459591/131072) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (461497/131072) := imul_nn (459591/131072) (461497/131072) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1799/512) (953/131072) (by norm_num) hx22
  have hc22 : (-4671083897/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4644527507/5000000000) := cos_encl2 _ (1799/512) (isub (-4671083897/5000000000) (-4644527507/5000000000) (imul_py (-9315734523/10000000000) (-1863097657/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-26433271/10000000000) (26433271/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3703264603/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1783851289/5000000000) := sin_encl2 _ (1799/512) (iadd (-3703264603/10000000000) (-1783851289/5000000000) (imul_py (-3635531639/10000000000) (-1817717771/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-16933241/2500000000) (16933241/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1967853837/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-966589943/5000000000) := imul_px (-1967853837/10000000000) (-966589943/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-780063431/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-74248789/1000000000) := imul_px (-780063431/10000000000) (-74248789/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-632417701/250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6136041167/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (4011863339/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (8221178247/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp186 rp187 h1 h2
  have hx23 : (3729161/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3745015/1048576) := imul_nn (3729161/1048576) (3745015/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7299/2048) (7927/1048576) (by norm_num) hx23
  have hc23 : (-4576090153/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9089940789/10000000000) := cos_encl2 _ (7299/2048) (isub (-4576090153/5000000000) (-9089940789/10000000000) (imul_py (-2280297717/2500000000) (-9120930227/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-15494719/5000000000) (15494719/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-4168207407/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4030181943/10000000000) := sin_encl2 _ (7299/2048) (iadd (-4168207407/10000000000) (-4030181943/10000000000) (imul_py (-1024813311/2500000000) (-2049568053/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-68954163/10000000000) (68954163/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1885131759/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1849517173/10000000000) := imul_px (-1885131759/10000000000) (-1849517173/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-429275861/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-820015321/10000000000) := imul_px (-429275861/5000000000) (-820015321/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27181839799/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26393681841/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (3123635499/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (32064697667/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp188 rp189 h1 h2
  have hx24 : (1890113/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1898175/524288) := imul_nn (1890113/524288) (1898175/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7399/2048) (4031/524288) (by norm_num) hx24
  have hc24 : (-2236285729/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8875074521/10000000000) := cos_encl2 _ (7399/2048) (isub (-2236285729/2500000000) (-8875074521/10000000000) (imul_py (-4455120199/5000000000) (-8909977039/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-17451259/5000000000) (17451259/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2304033901/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-223546023/500000000) := sin_encl2 _ (7399/2048) (iadd (-2304033901/5000000000) (-223546023/500000000) (imul_py (-4539561219/10000000000) (-4539427043/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-68506583/10000000000) (68506583/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-450848433/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-883594947/5000000000) := imul_px (-450848433/2500000000) (-883594947/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-929013731/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-890242153/10000000000) := imul_px (-929013731/10000000000) (-890242153/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28985233531/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5632174347/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (30307341259/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (15587227757/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp190 rp191 h1 h2
  have hx25 : (3828783/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3845073/1048576) := imul_nn (3828783/1048576) (3845073/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3747/1024) (8145/1048576) (by norm_num) hx25
  have hc25 : (-2182147337/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-540716289/625000000) := cos_encl2 _ (3747/1024) (isub (-2182147337/2500000000) (-540716289/625000000) (imul_py (-8690156071/10000000000) (-8689893901/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-38433277/10000000000) (38433277/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5015349081/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4880195153/10000000000) := sin_encl2 _ (3747/1024) (iadd (-5015349081/10000000000) (-4880195153/10000000000) (imul_py (-154620211/312500000) (-2473848741/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67502329/10000000000) (67502329/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1723906199/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-337464191/2000000000) := imul_px (-1723906199/10000000000) (-337464191/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-247634269/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-951799459/10000000000) := imul_px (-247634269/2500000000) (-951799459/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-3070913973/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-2984819269/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29316804183/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6044531211/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp192 rp193 h1 h2
  have hx26 : (3875435/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3891605/1048576) := imul_nn (3875435/1048576) (3891605/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7585/2048) (8085/1048576) (by norm_num) hx26
  have hc26 : (-8502889327/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-263139381/312500000) := cos_encl2 _ (7585/2048) (isub (-8502889327/10000000000) (-263139381/312500000) (imul_py (-4230900263/5000000000) (-8461548993/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-41088801/10000000000) (41088801/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5394215343/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5263568239/10000000000) := sin_encl2 _ (7585/2048) (iadd (-5394215343/10000000000) (-5263568239/10000000000) (imul_py (-1065794199/2000000000) (-5328812587/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-16311087/2500000000) (16311087/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1646466493/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1609883227/10000000000) := imul_px (-1646466493/10000000000) (-1609883227/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1044514927/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1006326261/10000000000) := imul_px (-1044514927/10000000000) (-1006326261/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32355606223/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31458075917/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (3534036157/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (14608164897/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp194 rp195 h1 h2
  have hx27 : (1960163/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1968413/524288) := imul_nn (1960163/524288) (1968413/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7673/2048) (4125/524288) (by norm_num) hx27
  have hc27 : (-4134914921/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2045019591/2500000000) := cos_encl2 _ (7673/2048) (isub (-4134914921/5000000000) (-2045019591/2500000000) (imul_py (-514067587/625000000) (-4112413407/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-894969/200000000) (894969/200000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-2876123399/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-351415247/625000000) := sin_encl2 _ (7673/2048) (iadd (-2876123399/5000000000) (-351415247/625000000) (imul_py (-2843766697/5000000000) (-1421839339/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-16178351/2500000000) (16178351/2500000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-196396503/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-383559531/2500000000) := imul_px (-196396503/1250000000) (-383559531/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1092860363/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1054571157/10000000000) := imul_px (-1092860363/10000000000) (-1054571157/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33926778247/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32992314041/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (27179428893/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (28161758637/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp196 rp197 h1 h2
  have hx28 : (990801/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (994991/262144) := imul_nn (990801/262144) (994991/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7757/2048) (2095/262144) (by norm_num) hx28
  have hc28 : (-4016531127/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-79365859/100000000) := cos_encl2 _ (7757/2048) (isub (-4016531127/5000000000) (-79365859/100000000) (imul_py (-319398063/400000000) (-7984696579/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-48110679/10000000000) (48110679/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1216765277/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1489001503/2500000000) := sin_encl2 _ (7757/2048) (iadd (-1216765277/2000000000) (-1489001503/2500000000) (imul_py (-3010006161/5000000000) (-240792803/400000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-63814063/10000000000) (63814063/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-299695009/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-29226611/200000000) := imul_px (-299695009/2000000000) (-29226611/200000000) hp28 hc28 (by norm_num)
  have hi28 : (-141858449/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1096654613/10000000000) := imul_px (-141858449/1250000000) (-1096654613/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-8856313323/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34453644591/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (26044561301/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (3383138003/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp198 rp199 h1 h2
  have hx29 : (4005259/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4021877/1048576) := imul_nn (4005259/1048576) (4021877/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7839/2048) (8309/1048576) (by norm_num) hx29
  have hc29 : (-7787778291/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-960892531/1250000000) := cos_encl2 _ (7839/2048) (isub (-7787778291/10000000000) (-960892531/1250000000) (imul_py (-7737580733/10000000000) (-3868668903/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-25098779/5000000000) (25098779/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6396125313/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6273300011/10000000000) := sin_encl2 _ (7839/2048) (iadd (-6396125313/10000000000) (-6273300011/10000000000) (imul_py (-1266962421/2000000000) (-6334613219/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7664151/1250000000) (7664151/1250000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-713629031/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-695201177/5000000000) := imul_px (-713629031/5000000000) (-695201177/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-586105631/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-567337841/5000000000) := imul_px (-586105631/5000000000) (-567337841/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18426255677/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7168809389/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (24872350039/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (12965214171/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp200 rp201 h1 h2
  have hx30 : (2022825/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2031191/524288) := imul_nn (2022825/524288) (2031191/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (3959/1024) (4183/524288) (by norm_num) hx30
  have hc30 : (-7540410029/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1858600399/2500000000) := cos_encl2 _ (3959/1024) (isub (-7540410029/10000000000) (-1858600399/2500000000) (imul_py (-7487524969/10000000000) (-58494427/78125000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-2644253/500000000) (2644253/500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1337647113/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1313709413/2000000000) := sin_encl2 _ (3959/1024) (iadd (-1337647113/2000000000) (-1313709413/2000000000) (imul_py (-6628496801/10000000000) (-6628285829/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14934691/2500000000) (14934691/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-169814459/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-660868449/5000000000) := imul_px (-169814459/1250000000) (-660868449/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-15062299/125000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-46711983/400000000) := imul_px (-15062299/125000000) (-46711983/400000000) hp30 hs30 (by norm_num)
  have hS30 : (-19105513513/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37165783843/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (23667366119/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (24762628767/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp202 rp203 h1 h2
  have hx31 : (4084323/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4101533/1048576) := imul_nn (4084323/1048576) (4101533/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (3997/1024) (8605/1048576) (by norm_num) hx31
  have hc31 : (-7293085191/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1794891327/2500000000) := cos_encl2 _ (3997/1024) (isub (-7293085191/10000000000) (-1794891327/2500000000) (imul_py (-1809111771/2500000000) (-1447240683/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-56638107/10000000000) (56638107/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-6961111803/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1368421903/2000000000) := sin_encl2 _ (3997/1024) (iadd (-6961111803/10000000000) (-1368421903/2000000000) (imul_py (-3450863429/5000000000) (-345074723/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-11876989/2000000000) (11876989/2000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-646212193/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-78459529/625000000) := imul_px (-646212193/5000000000) (-78459529/625000000) hp31 hc31 (by norm_num)
  have hi31 : (-1233594619/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1196348061/10000000000) := imul_px (-1233594619/10000000000) (-1196348061/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-9875862853/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38421136307/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (44867543/20000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (11783140353/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp204 rp205 h1 h2
  have hx32 : (4122179/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4139453/1048576) := imul_nn (4122179/1048576) (4139453/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2017/512) (8637/1048576) (by norm_num) hx32
  have hc32 : (-880170507/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1730799357/2500000000) := cos_encl2 _ (2017/512) (isub (-880170507/1250000000) (-1730799357/2500000000) (imul_py (-279295967/400000000) (-6982162309/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-58964881/10000000000) (58964881/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7216151483/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3550441099/5000000000) := sin_encl2 _ (2017/512) (iadd (-7216151483/10000000000) (-3550441099/5000000000) (imul_py (-7158638263/10000000000) (-3579197709/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-2875661/500000000) (2875661/500000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-76750751/625000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-297791559/2500000000) := imul_px (-76750751/625000000) (-297791559/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-78655931/625000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1221737673/10000000000) := imul_px (-78655931/625000000) (-1221737673/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-10182865857/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39612302543/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (5293819151/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (22344543033/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp206 rp207 h1 h2
  have hx33 : (1039755/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1044085/262144) := imul_nn (1039755/262144) (1044085/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2035/512) (2165/262144) (by norm_num) hx33
  have hc33 : (-3393788939/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1333024781/2000000000) := cos_encl2 _ (2035/512) (isub (-3393788939/5000000000) (-1333024781/2000000000) (imul_py (-840808199/1250000000) (-6726236191/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-30556143/5000000000) (30556143/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-745519189/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7343834199/10000000000) := sin_encl2 _ (2035/512) (iadd (-745519189/1000000000) (-7343834199/10000000000) (imul_py (-924954903/1250000000) (-1479877373/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-27776333/5000000000) (27776333/5000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-72846149/625000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-564491621/5000000000) := imul_px (-72846149/625000000) (-564491621/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-640089327/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1243947729/10000000000) := imul_px (-640089327/5000000000) (-1243947729/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-10474250453/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-8148257157/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (397901959/200000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2637574413/1250000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp208 rp209 h1 h2
  have hx34 : (4194153/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4211863/1048576) := imul_nn (4194153/1048576) (4211863/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8209/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-163443939/250000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-6408794059/10000000000) := cos_encl2 _ (8209/2048) (isub (-163443939/250000000) (-6408794059/10000000000) (imul_py (-3236695611/5000000000) (-6473160397/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-32183169/5000000000) (32183169/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-3838343767/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7567082943/10000000000) := sin_encl2 _ (8209/2048) (iadd (-3838343767/5000000000) (-7567082943/10000000000) (imul_py (-7622021129/10000000000) (-1905437337/2500000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-10933281/2000000000) (10933281/2000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-552939207/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-534615733/5000000000) := imul_px (-552939207/5000000000) (-534615733/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1298531333/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1262478263/10000000000) := imul_px (-1298531333/10000000000) (-1262478263/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21501440113/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41810517251/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (18596566617/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (19838117041/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp210 rp211 h1 h2
  have hx35 : (4229009/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4246639/1048576) := imul_nn (4229009/1048576) (4246639/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8277/2048) (8815/1048576) (by norm_num) hx35
  have hc35 : (-628264167/1000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1230145667/2000000000) := cos_encl2 _ (8277/2048) (isub (-628264167/1000000000) (-1230145667/2000000000) (imul_py (-6216794841/10000000000) (-1554143791/2500000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-65846829/10000000000) (65846829/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1576995951/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1945044569/2500000000) := sin_encl2 _ (8277/2048) (iadd (-1576995951/2000000000) (-1945044569/2500000000) (imul_py (-1958179351/2500000000) (-7832440627/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-52262351/10000000000) (52262351/10000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1047314529/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1011181457/10000000000) := imul_px (-1047314529/10000000000) (-1011181457/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1314423819/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1279063483/10000000000) := imul_px (-1314423819/10000000000) (-1279063483/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-8810038951/2000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10705424677/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (8641071399/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (9279526779/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp212 rp213 h1 h2
  have hx36 : (4262075/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4280133/1048576) := imul_nn (4262075/1048576) (4280133/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4171/1024) (9029/1048576) (by norm_num) hx36
  have hc36 : (-94284669/156250000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-736972181/1250000000) := cos_encl2 _ (4171/1024) (isub (-94284669/156250000) (-736972181/1250000000) (imul_py (-5965108703/10000000000) (-5964887561/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-69110113/10000000000) (69110113/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8077413887/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-7974388513/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8077413887/10000000000) (-7974388513/10000000000) (imul_py (-8026049973/10000000000) (-8025752427/10000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-25681957/5000000000) (25681957/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-991724061/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-477750199/5000000000) := imul_px (-991724061/10000000000) (-477750199/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-663761619/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-323092733/2500000000) := imul_px (-663761619/5000000000) (-323092733/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-1407559963/312500000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21888599553/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (398865489/250000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (8633341313/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp214 rp215 h1 h2
  have hx37 : (2147443/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2156429/524288) := imul_nn (2147443/524288) (2156429/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4203/1024) (4493/524288) (by norm_num) hx37
  have hc37 : (-1156353533/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2820434353/5000000000) := cos_encl2 _ (4203/1024) (isub (-1156353533/2000000000) (-2820434353/5000000000) (imul_py (-713927881/1250000000) (-5711213323/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-70344617/10000000000) (70344617/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8257455913/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8159263931/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8257455913/10000000000) (-8159263931/10000000000) (imul_py (-8208510631/10000000000) (-8208209213/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-24472641/5000000000) (24472641/5000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-18744093/200000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-225389259/2500000000) := imul_px (-18744093/200000000) (-225389259/2500000000) hp37 hc37 (by norm_num)
  have hi37 : (-669252599/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-81503867/625000000) := imul_px (-669252599/5000000000) (-81503867/625000000) hp37 hs37 (by norm_num)
  have hS37 : (-22989561733/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-22339378071/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (7308057181/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (7981310377/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp216 rp217 h1 h2
  have hx38 : (2163261/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2172355/524288) := imul_nn (2163261/524288) (2172355/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2117/512) (4547/524288) (by norm_num) hx38
  have hc38 : (-2766500467/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2693741021/5000000000) := cos_encl2 _ (2117/512) (isub (-2766500467/5000000000) (-2693741021/5000000000) (imul_py (-1092068833/2000000000) (-5460138811/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-72656769/10000000000) (72656769/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-168499669/200000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8329956373/10000000000) := sin_encl2 _ (2117/512) (iadd (-168499669/200000000) (-8329956373/10000000000) (imul_py (-1675525489/2000000000) (-4188656189/5000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-9471201/2000000000) (9471201/2000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-884908289/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-21236921/250000000) := imul_px (-884908289/10000000000) (-21236921/250000000) hp38 hc38 (by norm_num)
  have hi38 : (-168428891/1250000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1313434543/10000000000) := imul_px (-168428891/1250000000) (-1313434543/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-9372806351/2000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-22764116491/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (6634341617/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (14649186211/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp218 rp219 h1 h2
  have hx39 : (4357727/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4375969/1048576) := imul_nn (4357727/1048576) (4375969/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8529/2048) (9121/1048576) (by norm_num) hx39
  have hc39 : (-5282684857/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2566989257/5000000000) := cos_encl2 _ (8529/2048) (isub (-5282684857/10000000000) (-2566989257/5000000000) (imul_py (-40690861/78125000) (-5208233163/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-74254649/10000000000) (74254649/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1072728761/1250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1061362057/1250000000) := sin_encl2 _ (8529/2048) (iadd (-1072728761/1250000000) (-1061362057/1250000000) (imul_py (-2134131187/2500000000) (-2134050449/2500000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-2265267/500000000) (2265267/500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-833888007/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-399448803/5000000000) := imul_px (-833888007/10000000000) (-399448803/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-6773341/50000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-132126709/1000000000) := imul_px (-6773341/50000000) (-132126709/1000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23848959881/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-11581782647/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (5957007517/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (13327919121/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have e1 := imul_nx (11400817293/5000000000) (11831319941/5000000000) hM hS39 (by norm_num)
  have e2 := imul_nn (3378740201/2500000000) (7590666437/5000000000) hT hI39 (by norm_num)
  have e3 := icmul (-32521632273/10000000000) (-15578503317/5000000000) (((39:ℕ)):ℝ) (by positivity) hr39 (by norm_num)
  have hPR : (3794963117/10000000000) ≤ PRe 39 σ t ∧ PRe 39 σ t ≤ (3843483061/5000000000) := iadd (3794963117/10000000000) (3843483061/5000000000) (iadd (3631659539/1000000000) (9710993189/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-54330911729/10000000000) (-1313808469/250000000) hT hS39 (by norm_num)
  have f2 := imul_py (-6611897377/10000000000) (-2931964637/5000000000) hM hI39 (by norm_num)
  have f3 := icmul (-264160299/50000000) (-5152941651/1000000000) (((39:ℕ)):ℝ) (by positivity) hi39 (by norm_num)
  have hPI : (612486811/2000000000) ≤ PIm 39 σ t ∧ PIm 39 σ t ≤ (6891618417/10000000000) := isub (612486811/2000000000) (6891618417/10000000000) (isub (-9693396491/2000000000) (-45940441383/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3794963117/10000000000)^2 ≤ PRe 39 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (612486811/2000000000)^2 ≤ PIm 39 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 39 σ t (129/256) (65/128) (729/640) (2648335/16777216) (3794963117/10000000000) (612486811/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp39.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨50, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt220.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt220.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (989899273/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4980744389/10000000000) := imul_nn (989899273/2000000000) (4980744389/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5005617961/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2518409593/5000000000) := imul_nn (5005617961/10000000000) (2518409593/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2989899273/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14980744389/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5005617961/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2518409593/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (355401871/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1813539013/10000000000) := imul_nn (355401871/2000000000) (1813539013/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5457806487/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (85793311/156250000) := imul_nn (5457806487/10000000000) (85793311/156250000) hp3 hs3 (by norm_num)
  have hS3 : (418162643/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8397141701/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (163491007/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1052759109/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-37916053/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1286667/312500000) := imul_px (-37916053/5000000000) (-1286667/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4972423547/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2499929733/5000000000) := imul_nn (4972423547/10000000000) (2499929733/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8325336807/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8376555029/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3087169599/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3881862639/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt223.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1192865123/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1152094773/10000000000) := imul_px (-1192865123/10000000000) (-1152094773/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2141550879/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2159639851/5000000000) := imul_nn (2141550879/5000000000) (2159639851/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15457808491/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3120203057/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19718949753/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9923365129/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt224.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt224.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-58746699/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-917500523/5000000000) := imul_px (-58746699/312500000) (-917500523/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1799317301/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3640361779/10000000000) := imul_nn (1799317301/5000000000) (3640361779/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13577914123/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13766014239/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4663516871/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23487092037/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2302652717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2257255297/10000000000) := imul_px (-2302652717/10000000000) (-2257255297/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (743642927/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3018718771/10000000000) := imul_nn (743642927/2500000000) (3018718771/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5637630703/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5754379471/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26292156063/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3313226351/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt226.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2555064233/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-62759449/250000000) := imul_px (-2555064233/10000000000) (-62759449/250000000) hp8 hc8 (by norm_num)
  have hi8 : (2423958163/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1234395969/5000000000) := imul_nn (2423958163/10000000000) (1234395969/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8720197173/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4499190491/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14358057113/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14487301373/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt227.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt227.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1348186643/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2652688311/10000000000) := imul_px (-1348186643/5000000000) (-2652688311/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (7590113/39062500) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1988121521/10000000000) := imul_nn (7590113/39062500) (1988121521/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6023823887/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6345692671/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15329591577/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30962724267/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt228.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2763688293/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2721570023/10000000000) := imul_px (-2763688293/10000000000) (-2721570023/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (380801687/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1568018327/10000000000) := imul_nn (380801687/2500000000) (1568018327/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1630067797/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (453015331/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16091194951/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16265371297/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-694580931/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-342347923/1250000000) := imul_px (-694580931/2500000000) (-342347923/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1160441103/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (240680151/2000000000) := imul_nn (1160441103/10000000000) (240680151/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (48181187/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6916713/78125000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6668566201/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33734143349/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-275854729/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2721606187/10000000000) := imul_px (-275854729/1000000000) (-2721606187/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (421339631/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (110468547/1250000000) := imul_nn (421339631/5000000000) (110468547/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-113836771/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1836266923/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34185510267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1384715669/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt231.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2713909011/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1339847191/5000000000) := imul_px (-2713909011/10000000000) (-1339847191/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (113277253/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (302574981/5000000000) := imul_nn (113277253/2000000000) (302574981/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4990644431/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-903192261/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8687974133/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35223041687/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt232.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt232.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2652417593/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-655229731/2500000000) := imul_px (-2652417593/10000000000) (-655229731/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (324987519/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (45163189/1250000000) := imul_nn (324987519/10000000000) (45163189/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-955382753/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7136880229/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (35076884051/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35584347199/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt233.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt233.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2579516509/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-318828453/1250000000) := imul_px (-2579516509/10000000000) (-318828453/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (113038461/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (14783129/1000000000) := imul_nn (113038461/10000000000) (14783129/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10222578533/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9687507853/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (2199370157/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35732178489/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt234.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-499944213/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2471988681/10000000000) := imul_px (-499944213/2000000000) (-2471988681/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-18470537/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-40456629/10000000000) := imul_px (-18470537/2500000000) (-40456629/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6361149799/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6079748267/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8779010091/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1784586093/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3383971/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3397981/1048576) := imul_nn (3383971/1048576) (3397981/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6623/2048) (7005/1048576) (by norm_num) hx17
  have hc17 : (-4981798099/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621941257/625000000) := cos_encl2 _ (6623/2048) (isub (-4981798099/5000000000) (-621941257/625000000) (imul_py (-9957439253/10000000000) (-9957217057/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_nx (-1231389/2000000000) (1231389/2000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-61759467/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-171017957/2000000000) := sin_encl2 _ (6623/2048) (iadd (-61759467/625000000) (-171017957/2000000000) (imul_py (-14400483/156250000) (-184322069/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-831507/125000000) (831507/125000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-604132119/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-14918261/62500000) := imul_px (-604132119/2500000000) (-14918261/62500000) hp17 hc17 (by norm_num)
  have hi17 : (-239662079/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-25638379/1250000000) := imul_px (-239662079/10000000000) (-25638379/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-7569414037/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7273209147/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6975275657/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8871653707/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3452241/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3466927/1048576) := imul_nn (3452241/1048576) (3466927/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6757/2048) (7343/1048576) (by norm_num) hx18
  have hc18 : (-4943436561/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4932316093/5000000000) := cos_encl2 _ (6757/2048) (isub (-4943436561/5000000000) (-4932316093/5000000000) (imul_py (-2468968433/2500000000) (-1234453947/1250000000) pt236.1 hd18.1 (by norm_num)) (imul_nx (-1099939/1000000000) (1099939/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-819932647/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1501508639/10000000000) := sin_encl2 _ (6757/2048) (iadd (-819932647/5000000000) (-1501508639/10000000000) (imul_py (-98169139/625000000) (-1570667709/10000000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-6915907/1000000000) (6915907/1000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2330359679/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2299010629/10000000000) := imul_px (-2330359679/10000000000) (-2299010629/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-193260089/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-349935431/10000000000) := imul_px (-193260089/5000000000) (-349935431/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17469187753/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16845428923/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (34489858107/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (35136679397/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3516819/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3531373/1048576) := imul_nn (3516819/1048576) (3531373/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6883/2048) (7277/1048576) (by norm_num) hx19
  have hc19 : (-1955141697/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-19033761/19531250) := cos_encl2 _ (6883/2048) (isub (-1955141697/2000000000) (-19033761/19531250) (imul_py (-4880307291/5000000000) (-1952075907/2000000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-15093903/10000000000) (15093903/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-448537307/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2107159013/10000000000) := sin_encl2 _ (6883/2048) (iadd (-448537307/2000000000) (-2107159013/10000000000) (imul_py (-1087474481/5000000000) (-1087448293/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-67737573/10000000000) (67737573/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1121351449/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-69067287/312500000) := imul_px (-1121351449/5000000000) (-69067287/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-16078373/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-95577377/2000000000) := imul_px (-16078373/312500000) (-95577377/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19711890651/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19055582107/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (33975350171/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (541543633/156250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3578083/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3592989/1048576) := imul_nn (3578083/1048576) (3592989/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7003/2048) (7453/1048576) (by norm_num) hx20
  have hc20 : (-60224961/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2399190163/2500000000) := cos_encl2 _ (7003/2048) (isub (-60224961/62500000) (-2399190163/2500000000) (imul_py (-9616498663/10000000000) (-9616255749/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-19495097/10000000000) (19495097/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2811151821/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2674379493/10000000000) := sin_encl2 _ (7003/2048) (iadd (-2811151821/10000000000) (-2674379493/10000000000) (imul_py (-2742800299/10000000000) (-548546203/2000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-34175761/5000000000) (34175761/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1077337559/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-33139603/156250000) := imul_px (-1077337559/5000000000) (-33139603/156250000) hp20 hc20 (by norm_num)
  have hi20 : (-628593069/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-591051937/10000000000) := imul_px (-628593069/10000000000) (-591051937/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21866565769/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21176516699/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16673378551/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1362709623/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1818179/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1825725/524288) := imul_nn (1818179/524288) (1825725/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7117/2048) (3773/524288) (by norm_num) hx21
  have hc21 : (-9472565631/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4712602477/5000000000) := cos_encl2 _ (7117/2048) (isub (-9472565631/10000000000) (-4712602477/5000000000) (imul_py (-9449007631/10000000000) (-4724381477/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-11779/5000000) (11779/5000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3341568209/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-641097053/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3341568209/10000000000) (-641097053/2000000000) (imul_py (-3273569121/10000000000) (-3273484353/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-4249943/625000000) (4249943/625000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1033542299/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-2032431613/10000000000) := imul_px (-1033542299/5000000000) (-2032431613/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-729190427/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-345612091/5000000000) := imul_px (-729190427/10000000000) (-345612091/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23933650367/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2901118539/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1304702667/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (33376516393/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3691921/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3707503/1048576) := imul_nn (3691921/1048576) (3707503/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3613/1024) (7791/1048576) (by norm_num) hx22
  have hc22 : (-4644752689/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2308300803/2500000000) := cos_encl2 _ (3613/1024) (isub (-4644752689/5000000000) (-2308300803/2500000000) (imul_py (-4630741059/5000000000) (-1157653309/1250000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-1401163/500000000) (1401163/500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3840411193/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-92567001/250000000) := sin_encl2 _ (3613/1024) (iadd (-3840411193/10000000000) (-92567001/250000000) (imul_py (-3771597671/10000000000) (-1885746781/5000000000) pt240.2 hd22.1 (by norm_num)) (imul_nx (-34406761/5000000000) (34406761/5000000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1980530603/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-486224639/2500000000) := imul_px (-1980530603/10000000000) (-486224639/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-818778997/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-779939193/10000000000) := imul_px (-818778997/10000000000) (-779939193/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2591418097/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6288461717/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (15899393839/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (81491443/25000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (1872507/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1880453/524288) := imul_nn (1872507/524288) (1880453/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3665/1024) (3973/524288) (by norm_num) hx23
  have hc23 : (-1136275681/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-180514653/200000000) := cos_encl2 _ (3665/1024) (isub (-1136275681/1250000000) (-180514653/200000000) (imul_py (-9058099089/10000000000) (-9057839009/10000000000) pt241.1 hd23.1 (by norm_num)) (imul_nx (-32106359/10000000000) (32106359/10000000000) pt241.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1076371151/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-833616057/2000000000) := sin_encl2 _ (3665/1024) (iadd (-1076371151/2500000000) (-833616057/2000000000) (imul_py (-423684327/1000000000) (-4236721619/10000000000) pt241.2 hd23.1 (by norm_num)) (imul_nx (-34320667/5000000000) (34320667/5000000000) pt241.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-473860073/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-929541927/5000000000) := imul_px (-473860073/2500000000) (-929541927/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-224439069/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-171704859/2000000000) := imul_px (-224439069/2500000000) (-171704859/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13904810631/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13506465361/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (15450515701/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (6347610581/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (948957/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (952867/262144) := imul_nn (948957/262144) (952867/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7429/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-8877613911/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8807718879/10000000000) := cos_encl2 _ (7429/2048) (isub (-8877613911/10000000000) (-8807718879/10000000000) (imul_py (-176855787/200000000) (-110531793/125000000) pt242.1 hd24.1 (by norm_num)) (imul_nx (-34824561/10000000000) (34824561/10000000000) pt242.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4735537781/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-920702719/2000000000) := sin_encl2 _ (7429/2048) (iadd (-4735537781/10000000000) (-920702719/2000000000) (imul_py (-4669590617/10000000000) (-4669460759/10000000000) pt242.2 hd24.1 (by norm_num)) (imul_nx (-16486791/2500000000) (16486791/2500000000) pt242.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-453034119/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1775685607/10000000000) := imul_px (-453034119/2500000000) (-1775685607/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-483319101/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-928094203/10000000000) := imul_px (-483319101/5000000000) (-928094203/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14810878869/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28788616329/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (74835983/25000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (15404979351/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3844149/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3860427/1048576) := imul_nn (3844149/1048576) (3860427/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1881/512) (8139/1048576) (by norm_num) hx25
  have hc25 : (-2164034247/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4288549823/5000000000) := cos_encl2 _ (1881/512) (isub (-2164034247/2500000000) (-4288549823/5000000000) (imul_py (-8616748103/10000000000) (-8616488531/10000000000) pt243.1 hd25.1 (by norm_num)) (imul_nx (-7877777/2000000000) (7877777/2000000000) pt243.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-642686423/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5007572887/10000000000) := sin_encl2 _ (1881/512) (iadd (-642686423/1250000000) (-5007572887/10000000000) (imul_py (-507460857/1000000000) (-5074455701/10000000000) pt243.2 hd25.1 (by norm_num)) (imul_nx (-33441407/5000000000) (33441407/5000000000) pt243.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1731228843/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-338796851/2000000000) := imul_px (-1731228843/10000000000) (-338796851/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-205659827/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-30906243/312500000) := imul_px (-205659827/2000000000) (-30906243/312500000) hp25 hs25 (by norm_num)
  have hS25 : (-31352986581/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3810325073/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5781218813/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (14910479463/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (486415/131072) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (488433/131072) := imul_nn (486415/131072) (488433/131072) hT hL26 (by norm_num)
  have hd26 := dtrig _ (119/32) (1009/131072) (by norm_num) hx26
  have hc26 : (-8422175099/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1667583761/2000000000) := cos_encl2 _ (119/32) (isub (-8422175099/10000000000) (-1667583761/2000000000) (imul_py (-1676034221/2000000000) (-8379922799/10000000000) pt244.1 hd26.1 (by norm_num)) (imul_nx (-21001997/5000000000) (21001997/5000000000) pt244.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-345059411/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2695883397/5000000000) := sin_encl2 _ (119/32) (iadd (-345059411/625000000) (-2695883397/5000000000) (imul_py (-5456439523/10000000000) (-5456277847/10000000000) pt244.2 hd26.1 (by norm_num)) (imul_nx (-64511053/10000000000) (64511053/10000000000) pt244.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-330345111/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-403629939/2500000000) := imul_px (-330345111/2000000000) (-403629939/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-1082748227/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1044039191/10000000000) := imul_px (-1082748227/10000000000) (-1044039191/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-4125589017/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1604856017/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (13911672919/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5755383947/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (3936169/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3952727/1048576) := imul_nn (3936169/1048576) (3952727/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (963/256) (8279/1048576) (by norm_num) hx27
  have hc27 : (-2045983849/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4045957311/5000000000) := cos_encl2 _ (963/256) (isub (-2045983849/2500000000) (-4045957311/5000000000) (imul_py (-4069025919/5000000000) (-406889909/500000000) pt245.1 hd27.1 (by norm_num)) (imul_nx (-22941779/5000000000) (22941779/5000000000) pt245.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5875631573/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5746942951/10000000000) := sin_encl2 _ (963/256) (iadd (-5875631573/10000000000) (-5746942951/10000000000) (imul_py (-5811377831/10000000000) (-5811196693/10000000000) pt245.2 hd27.1 (by norm_num)) (imul_nx (-32126871/5000000000) (32126871/5000000000) pt245.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-393750053/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-768683889/5000000000) := imul_px (-393750053/2500000000) (-768683889/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1130766621/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-54592549/500000000) := imul_px (-1130766621/10000000000) (-54592549/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-8644928087/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16817244059/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (26692579217/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5537013751/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (3979593/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3996343/1048576) := imul_nn (3979593/1048576) (3996343/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7789/2048) (8375/1048576) (by norm_num) hx28
  have hc28 : (-992373821/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-392029689/500000000) := cos_encl2 _ (7789/2048) (isub (-992373821/1250000000) (-392029689/500000000) (imul_py (-1972479501/2500000000) (-986208293/1250000000) pt246.1 hd28.1 (by norm_num)) (imul_nx (-12268141/2500000000) (12268141/2500000000) pt246.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-775881777/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6080824339/10000000000) := sin_encl2 _ (7789/2048) (iadd (-775881777/1250000000) (-6080824339/10000000000) (imul_py (-384002329/625000000) (-6143841291/10000000000) pt246.2 hd28.1 (by norm_num)) (imul_nx (-7877119/1250000000) (7877119/1250000000) pt246.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-750164617/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-292513987/2000000000) := imul_px (-750164617/5000000000) (-292513987/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-586511901/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-567152891/5000000000) := imul_px (-586511901/5000000000) (-567152891/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18040020791/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35097058053/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5103911083/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (26550762973/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1005369/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1009607/262144) := imul_nn (1005369/262144) (1009607/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7871/2048) (2119/262144) (by norm_num) hx29
  have hc29 : (-3844918129/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-47407699/62500000) := cos_encl2 _ (7871/2048) (isub (-3844918129/5000000000) (-47407699/62500000) (imul_py (-1909414703/2500000000) (-3818704643/5000000000) pt247.1 hd29.1 (by norm_num)) (imul_nx (-26088723/5000000000) (26088723/5000000000) pt247.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1629167857/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3196492451/5000000000) := sin_encl2 _ (7871/2048) (iadd (-1629167857/2500000000) (-3196492451/5000000000) (imul_py (-806866701/1250000000) (-3227361361/5000000000) pt247.2 hd29.1 (by norm_num)) (imul_nx (-3086891/500000000) (3086891/500000000) pt247.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-713983877/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-695067661/5000000000) := imul_px (-713983877/5000000000) (-695067661/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-30252909/250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-146454227/1250000000) := imul_px (-30252909/250000000) (-146454227/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-4688501167/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-291897547/80000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4861887811/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (25379129157/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (126949/32768) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (127483/32768) := imul_nn (126949/32768) (127483/32768) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7951/2048) (267/32768) (by norm_num) hx30
  have hc30 : (-1486947409/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1464903897/2000000000) := cos_encl2 _ (7951/2048) (isub (-1486947409/2000000000) (-1464903897/2000000000) (imul_py (-7379750757/10000000000) (-7379505773/10000000000) pt248.1 hd30.1 (by norm_num)) (imul_nx (-3436643/625000000) (3436643/625000000) pt248.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-106381427/156250000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6687924033/10000000000) := sin_encl2 _ (7951/2048) (iadd (-106381427/156250000) (-6687924033/10000000000) (imul_py (-6748279691/10000000000) (-674805567/1000000000) pt248.2 hd30.1 (by norm_num)) (imul_nx (-60131637/10000000000) (60131637/10000000000) pt248.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-339348037/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-659808817/5000000000) := imul_px (-339348037/2500000000) (-659808817/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1243041149/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1204925799/10000000000) := imul_px (-1243041149/10000000000) (-1204925799/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9716350371/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37806811009/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (11533198953/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (12087101679/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (1025309/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1029603/262144) := imul_nn (1025309/262144) (1029603/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8027/2048) (2147/262144) (by norm_num) hx31
  have hc31 : (-7181776853/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7066590247/10000000000) := cos_encl2 _ (8027/2048) (isub (-7181776853/10000000000) (-7066590247/10000000000) (imul_py (-7124303023/10000000000) (-7124064077/10000000000) pt249.1 hd31.1 (by norm_num)) (imul_nx (-5747383/1000000000) (5747383/1000000000) pt249.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7075777911/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-217463883/312500000) := sin_encl2 _ (8027/2048) (iadd (-7075777911/10000000000) (-217463883/312500000) (imul_py (-1754357191/2500000000) (-7017193403/10000000000) pt249.2 hd31.1 (by norm_num)) (imul_nx (-58349147/10000000000) (58349147/10000000000) pt249.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-2015447/15625000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-125228459/1000000000) := imul_px (-2015447/15625000) (-125228459/1000000000) hp31 hc31 (by norm_num)
  have hi31 : (-254169619/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1233190707/10000000000) := imul_px (-254169619/2000000000) (-1233190707/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-10038821891/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39059095599/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (21795549811/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (22941012651/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1034863/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1039249/262144) := imul_nn (1034863/262144) (1039249/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4051/1024) (2193/262144) (by norm_num) hx32
  have hc32 : (-6923445823/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3400754879/5000000000) := cos_encl2 _ (4051/1024) (isub (-6923445823/10000000000) (-3400754879/5000000000) (imul_py (-6862597859/10000000000) (-3431178861/5000000000) pt250.1 hd32.1 (by norm_num)) (imul_nx (-15211991/2500000000) (15211991/2500000000) pt250.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7330975157/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3607950357/5000000000) := sin_encl2 _ (4051/1024) (iadd (-7330975157/10000000000) (-3607950357/5000000000) (imul_py (-3636782597/5000000000) (-7273310677/10000000000) pt250.2 hd32.1 (by norm_num)) (imul_nx (-57409963/10000000000) (57409963/10000000000) pt250.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1223904781/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-593089731/5000000000) := imul_px (-1223904781/10000000000) (-593089731/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1295946523/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1258449011/10000000000) := imul_px (-1295946523/10000000000) (-1258449011/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-8275838469/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40245275061/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2562450411/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (542064091/250000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4175759/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4193393/1048576) := imul_nn (4175759/1048576) (4193393/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8173/2048) (8817/1048576) (by norm_num) hx33
  have hc33 : (-3334744269/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6543008073/10000000000) := cos_encl2 _ (8173/2048) (isub (-3334744269/5000000000) (-6543008073/10000000000) (imul_py (-165159127/250000000) (-6606131531/10000000000) pt251.1 hd33.1 (by norm_num)) (imul_nx (-31561729/5000000000) (31561729/5000000000) pt251.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-3781304651/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-931405507/1250000000) := sin_encl2 _ (8173/2048) (iadd (-3781304651/5000000000) (-931405507/1250000000) (imul_py (-3753529687/5000000000) (-14661707/19531250) pt251.2 hd33.1 (by norm_num)) (imul_nx (-6943741/1250000000) (6943741/1250000000) pt251.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1161009951/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1123539789/10000000000) := imul_px (-1161009951/10000000000) (-1123539789/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1316482457/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-319874631/2500000000) := imul_px (-1316482457/10000000000) (-319874631/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-5317525287/1250000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-827376297/200000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (19183120831/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (5100766279/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (1052909/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1057299/262144) := imul_nn (1052909/262144) (1057299/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8243/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6410679717/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1256206573/2000000000) := cos_encl2 _ (8243/2048) (isub (-6410679717/10000000000) (-1256206573/2000000000) (imul_py (-6345967523/10000000000) (-6345745059/10000000000) pt252.1 hd34.1 (by norm_num)) (imul_nx (-32356097/5000000000) (32356097/5000000000) pt252.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-3890785353/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3837513449/5000000000) := sin_encl2 _ (8243/2048) (iadd (-3890785353/5000000000) (-3837513449/5000000000) (imul_py (-3864217133/5000000000) (-3864081669/5000000000) pt252.2 hd34.1 (by norm_num)) (imul_nx (-1328411/250000000) (1328411/250000000) pt252.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-54971167/500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1062450903/10000000000) := imul_px (-54971167/500000000) (-1062450903/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-166816173/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-81140509/625000000) := imul_px (-166816173/1250000000) (-81140509/625000000) hp34 hs34 (by norm_num)
  have hS34 : (-10909906409/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-42431265753/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (17848591447/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (4776204243/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (1061621/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1065995/262144) := imul_nn (1061621/262144) (1065995/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8311/2048) (2187/262144) (by norm_num) hx35
  have hc35 : (-6152107121/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-3009749317/5000000000) := cos_encl2 _ (8311/2048) (isub (-6152107121/10000000000) (-3009749317/5000000000) (imul_py (-243436351/400000000) (-304284849/500000000) pt253.1 hd35.1 (by norm_num)) (imul_nx (-33099173/5000000000) (33099173/5000000000) pt253.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-3992807487/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-7883792489/10000000000) := sin_encl2 _ (8311/2048) (iadd (-3992807487/5000000000) (-7883792489/10000000000) (imul_py (-7934841801/10000000000) (-3967282831/5000000000) pt253.2 hd35.1 (by norm_num)) (imul_nx (-50773173/10000000000) (50773173/10000000000) pt253.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1039896967/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-1003446867/10000000000) := imul_px (-1039896967/10000000000) (-1003446867/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1349816677/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-20534743/156250000) := imul_px (-1349816677/10000000000) (-20534743/156250000) hp35 hs35 (by norm_num)
  have hS35 : (-44679522603/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-2171735631/500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (1649877477/1000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (889529671/500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (1070033/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1074479/262144) := imul_nn (1070033/262144) (1074479/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8377/2048) (2223/262144) (by norm_num) hx36
  have hc36 : (-5895996351/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2878977433/5000000000) := cos_encl2 _ (8377/2048) (isub (-5895996351/10000000000) (-2878977433/5000000000) (imul_py (-364192523/625000000) (-5826870849/10000000000) pt254.1 hd36.1 (by norm_num)) (imul_nx (-68915983/10000000000) (68915983/10000000000) pt254.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4088114911/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-807710949/1000000000) := sin_encl2 _ (8377/2048) (iadd (-4088114911/5000000000) (-807710949/1000000000) (imul_py (-101585197/125000000) (-253953861/312500000) pt254.2 hd36.1 (by norm_num)) (imul_nx (-24707031/5000000000) (24707031/5000000000) pt254.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-982666879/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-189263671/2000000000) := imul_px (-982666879/10000000000) (-189263671/2000000000) hp36 hc36 (by norm_num)
  have hi36 : (-340676527/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-663735401/5000000000) := imul_px (-340676527/2500000000) (-663735401/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22831094741/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-1775241239/400000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (7568034331/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (8231561309/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4312857/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4330727/1048576) := imul_nn (4312857/1048576) (4330727/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8441/2048) (8935/1048576) (by norm_num) hx37
  have hc37 : (-352567533/625000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-687418077/1250000000) := cos_encl2 _ (8441/2048) (isub (-352567533/625000000) (-687418077/1250000000) (imul_py (-2785156843/5000000000) (-2785055729/5000000000) pt255.1 hd37.1 (by norm_num)) (imul_nx (-35383421/5000000000) (35383421/5000000000) pt255.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-66819037/80000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8257147941/10000000000) := sin_encl2 _ (8441/2048) (iadd (-66819037/80000000) (-8257147941/10000000000) (imul_py (-1038114317/1250000000) (-830461303/1000000000) pt255.2 hd37.1 (by norm_num)) (imul_nx (-47465089/10000000000) (47465089/10000000000) pt255.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-231847207/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-178284641/2000000000) := imul_px (-231847207/2500000000) (-178284641/2000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1373124087/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-267690563/2000000000) := imul_px (-1373124087/10000000000) (-267690563/2000000000) hp37 hs37 (by norm_num)
  have hS37 : (-4658957831/1000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-2263622709/500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (550517783/400000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (15124669803/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2172241/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2181295/524288) := imul_nn (2172241/524288) (2181295/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8503/2048) (4527/524288) (by norm_num) hx38
  have hc38 : (-5389513761/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-524305091/1000000000) := cos_encl2 _ (8503/2048) (isub (-5389513761/10000000000) (-524305091/1000000000) (imul_py (-1329095357/2500000000) (-5316183243/10000000000) pt256.1 hd38.1 (by norm_num)) (imul_nx (-73132333/10000000000) (73132333/10000000000) pt256.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8515620619/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1052936947/1250000000) := sin_encl2 _ (8503/2048) (iadd (-8515620619/10000000000) (-1052936947/1250000000) (imul_py (-1693943193/2000000000) (-846940023/1000000000) pt256.2 hd38.1 (by norm_num)) (imul_nx (-22952327/5000000000) (22952327/5000000000) pt256.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-437147641/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-838534209/10000000000) := imul_px (-437147641/5000000000) (-838534209/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-276283437/2000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1347190657/10000000000) := imul_px (-276283437/2000000000) (-1347190657/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-5932984199/1250000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-46110988389/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1238152739/1000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (6888739573/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2187867/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2196901/524288) := imul_nn (2187867/524288) (2196901/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2141/512) (4517/524288) (by norm_num) hx39
  have hc39 : (-1027218267/2000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4987298523/10000000000) := cos_encl2 _ (2141/512) (isub (-1027218267/2000000000) (-4987298523/10000000000) (imul_py (-253089443/500000000) (-2530800499/5000000000) pt257.1 hd39.1 (by norm_num)) (imul_nx (-2972099/400000000) (2972099/400000000) pt257.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1733578983/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1716071043/2000000000) := sin_encl2 _ (2141/512) (iadd (-1733578983/2000000000) (-1716071043/2000000000) (imul_py (-539017819/625000000) (-4311982513/5000000000) pt257.2 hd39.1 (by norm_num)) (imul_nx (-43609811/10000000000) (43609811/10000000000) pt257.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-822433551/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-787258881/10000000000) := imul_px (-822433551/10000000000) (-787258881/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-693987619/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-338608207/2500000000) := imul_px (-693987619/5000000000) (-338608207/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-48286307143/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-4689824727/1000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1374194019/1250000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (6211523159/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2202923/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2212053/524288) := imul_nn (2202923/524288) (2212053/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8623/2048) (4565/524288) (by norm_num) hx40
  have hc40 : (-1221899943/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4734756581/10000000000) := cos_encl2 _ (8623/2048) (isub (-1221899943/2500000000) (-4734756581/10000000000) (imul_py (-2405634683/5000000000) (-4811086987/10000000000) pt258.1 hd40.1 (by norm_num)) (imul_nx (-38165203/5000000000) (38165203/5000000000) pt258.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-8808401349/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-8724285147/10000000000) := sin_encl2 _ (8623/2048) (iadd (-8808401349/10000000000) (-8724285147/10000000000) (imul_py (-4383254701/5000000000) (-4383088547/5000000000) pt258.2 hd40.1 (by norm_num)) (imul_nx (-41891947/10000000000) (41891947/10000000000) pt258.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-772798029/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-147583993/2000000000) := imul_px (-772798029/10000000000) (-147583993/2000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1392731713/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1359694861/10000000000) := imul_px (-1392731713/10000000000) (-1359694861/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-12264776293/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-9527233447/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (9600820439/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (11063351457/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2217733/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2226939/524288) := imul_nn (2217733/524288) (2226939/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8681/2048) (4603/524288) (by norm_num) hx41
  have hc41 : (-2319617011/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4482796151/10000000000) := cos_encl2 _ (8681/2048) (isub (-2319617011/5000000000) (-4482796151/10000000000) (imul_py (-228055149/500000000) (-4560927193/10000000000) pt259.1 hd41.1 (by norm_num)) (imul_nx (-39065521/5000000000) (39065521/5000000000) pt259.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2234819213/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-885884523/1000000000) := sin_encl2 _ (8681/2048) (iadd (-2234819213/2500000000) (-885884523/1000000000) (imul_py (-889923253/1000000000) (-556180597/625000000) pt259.2 hd41.1 (by norm_num)) (imul_nx (-20022161/5000000000) (20022161/5000000000) pt259.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-724527201/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-172503/2500000) := imul_px (-724527201/10000000000) (-172503/2500000) hp41 hc41 (by norm_num)
  have hi41 : (-698040797/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-681796507/5000000000) := imul_px (-698040797/5000000000) (-681796507/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-49783632373/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9665235847/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (1640947769/2000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (9699758443/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4464067/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4482621/1048576) := imul_nn (4464067/1048576) (4482621/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8737/2048) (9277/1048576) (by norm_num) hx42
  have hc42 : (-1098974337/2500000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4236113521/10000000000) := cos_encl2 _ (8737/2048) (isub (-1098974337/2500000000) (-4236113521/10000000000) (imul_py (-2158044947/5000000000) (-172636839/400000000) pt260.1 hd42.1 (by norm_num)) (imul_nx (-39903727/5000000000) (39903727/5000000000) pt260.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9058793433/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-561379341/625000000) := sin_encl2 _ (8737/2048) (iadd (-9058793433/10000000000) (-561379341/625000000) (imul_py (-2255151991/2500000000) (-360810197/400000000) pt260.2 hd42.1 (by norm_num)) (imul_nx (-38185469/10000000000) (38185469/10000000000) pt260.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-169575577/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-161042959/2500000000) := imul_px (-169575577/2500000000) (-161042959/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-1397803453/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1365873729/10000000000) := imul_px (-1397803453/10000000000) (-1365873729/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-50461934681/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-48970351071/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (212716731/312500000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (4166942357/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4492167/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4510841/1048576) := imul_nn (4492167/1048576) (4510841/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (1099/256) (9337/1048576) (by norm_num) hx43
  have hc43 : (-830727337/2000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-249426371/625000000) := cos_encl2 _ (1099/256) (isub (-830727337/2000000000) (-249426371/625000000) (imul_py (-2036155017/5000000000) (-4072148587/10000000000) pt261.1 hd43.1 (by norm_num)) (imul_nx (-81326651/10000000000) (81326651/10000000000) pt261.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-183390273/200000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-568539259/625000000) := sin_encl2 _ (1099/256) (iadd (-183390273/200000000) (-568539259/625000000) (imul_py (-456662597/500000000) (-4566444927/5000000000) pt261.2 hd43.1 (by norm_num)) (imul_nx (-3626171/1000000000) (3626171/1000000000) pt261.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-633424287/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-14992947/250000000) := imul_px (-633424287/10000000000) (-14992947/250000000) hp43 hc43 (by norm_num)
  have hi43 : (-699169557/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-273397843/2000000000) := imul_px (-699169557/5000000000) (-273397843/2000000000) hp43 hs43 (by norm_num)
  have hS43 : (-6386919871/1250000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-49570068951/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (2704298139/5000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (6966895499/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4519811/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4538493/1048576) := imul_nn (4519811/1048576) (4538493/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4423/1024) (9341/1048576) (by norm_num) hx44
  have hc44 : (-3912393887/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-58557229/156250000) := cos_encl2 _ (4423/1024) (isub (-3912393887/10000000000) (-58557229/156250000) (imul_py (-3830104259/10000000000) (-957488071/2500000000) pt262.1 hd44.1 (by norm_num)) (imul_nx (-20572407/2500000000) (20572407/2500000000) pt262.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4635779903/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-1840590811/2000000000) := sin_encl2 _ (4423/1024) (iadd (-4635779903/5000000000) (-1840590811/2000000000) (imul_py (-2309360049/2500000000) (-1847414733/2000000000) pt262.2 hd44.1 (by norm_num)) (imul_nx (-3411961/1000000000) (3411961/1000000000) pt262.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-589816159/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-278345309/5000000000) := imul_px (-589816159/10000000000) (-278345309/5000000000) hp44 hc44 (by norm_num)
  have hi44 : (-698870813/5000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-273407649/2000000000) := imul_px (-698870813/5000000000) (-273407649/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-51685175127/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-50126759569/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (1002713663/2500000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (2799928627/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (1136547/262144) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (1141341/262144) := imul_nn (1136547/262144) (1141341/262144) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4449/1024) (2397/262144) (by norm_num) hx45
  have hc45 : (-147187121/400000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1754436399/5000000000) := cos_encl2 _ (4449/1024) (isub (-147187121/400000000) (-1754436399/5000000000) (imul_py (-3594350543/10000000000) (-89855007/250000000) pt263.1 hd45.1 (by norm_num)) (imul_nx (-42663741/5000000000) (42663741/5000000000) pt263.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4682283581/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1859688959/2000000000) := sin_encl2 _ (4449/1024) (iadd (-4682283581/5000000000) (-1859688959/2000000000) (imul_py (-4665850517/5000000000) (-9331310923/10000000000) pt263.2 hd45.1 (by norm_num)) (imul_nx (-2054133/625000000) (2054133/625000000) pt263.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-548534519/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-257675463/5000000000) := imul_px (-548534519/10000000000) (-257675463/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-174498567/1250000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-27313399/200000000) := imul_px (-174498567/1250000000) (-27313399/200000000) hp45 hs45 (by norm_num)
  have hS45 : (-26116854823/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-10128422099/2000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (653716529/2500000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (529273413/1250000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (571613/131072) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (573987/131072) := imul_nn (571613/131072) (573987/131072) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4475/1024) (1187/131072) (by norm_num) hx46
  have hc46 : (-430198453/1250000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-102213569/312500000) := cos_encl2 _ (4475/1024) (isub (-430198453/1250000000) (-102213569/312500000) (imul_py (-3356279731/10000000000) (-3356142101/10000000000) pt264.1 hd46.1 (by norm_num)) (imul_nx (-85307893/10000000000) (85307893/10000000000) pt264.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4725170487/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-4694582571/5000000000) := sin_encl2 _ (4475/1024) (iadd (-4725170487/5000000000) (-4694582571/5000000000) (imul_py (-4709973099/5000000000) (-4709779959/5000000000) pt264.2 hd46.1 (by norm_num)) (imul_nx (-3799347/1250000000) (3799347/1250000000) pt264.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-101486983/2000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-475098879/10000000000) := imul_px (-101486983/2000000000) (-475098879/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-696689071/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-340951387/2500000000) := imul_px (-696689071/5000000000) (-340951387/2500000000) hp46 hs46 (by norm_num)
  have hS46 : (-52741144561/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-25558604687/5000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (610743987/5000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (717595439/2500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (1149621/262144) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (1154379/262144) := imul_nn (1149621/262144) (1154379/262144) hT hL47 (by norm_num)
  have hd47 := dtrig _ (1125/256) (2379/262144) (by norm_num) hx47
  have hc47 : (-160576443/500000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-759747221/2500000000) := cos_encl2 _ (1125/256) (isub (-160576443/500000000) (-759747221/2500000000) (imul_py (-1562661611/5000000000) (-1562597261/5000000000) pt265.1 hd47.1 (by norm_num)) (imul_nx (-43102819/5000000000) (43102819/5000000000) pt265.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-4763717041/5000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9470317267/10000000000) := sin_encl2 _ (1125/256) (iadd (-4763717041/5000000000) (-9470317267/10000000000) (imul_py (-4749535629/5000000000) (-9498680091/10000000000) pt265.2 hd47.1 (by norm_num)) (imul_nx (-3545353/1250000000) (3545353/1250000000) pt265.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-93690023/2000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-218332337/5000000000) := imul_px (-93690023/2000000000) (-218332337/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1389720529/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-272153217/2000000000) := imul_px (-1389720529/10000000000) (-272153217/2000000000) hp47 hs47 (by norm_num)
  have hS47 : (-13302398669/2500000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-402764641/78125000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-33646511/2000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (1509615671/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (2311705/524288) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (2321383/524288) := imul_nn (2311705/524288) (2321383/524288) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9049/2048) (4839/524288) (by norm_num) hx48
  have hc48 : (-2985515907/10000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-561743223/2000000000) := cos_encl2 _ (9049/2048) (isub (-2985515907/10000000000) (-561743223/2000000000) (imul_py (-181073607/625000000) (-289705431/1000000000) pt266.1 hd48.1 (by norm_num)) (imul_nx (-17667639/2000000000) (17667639/2000000000) pt266.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9597861181/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4771986791/5000000000) := sin_encl2 _ (9049/2048) (iadd (-9597861181/10000000000) (-4771986791/5000000000) (imul_py (-1914224243/2000000000) (-2392678387/2500000000) pt266.2 hd48.1 (by norm_num)) (imul_nx (-13369983/5000000000) (13369983/5000000000) pt266.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-430922541/10000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-49914819/1250000000) := imul_px (-430922541/10000000000) (-49914819/1250000000) hp48 hc48 (by norm_num)
  have hi48 : (-69266667/500000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-271375643/2000000000) := imul_px (-69266667/500000000) (-271375643/2000000000) hp48 hs48 (by norm_num)
  have hS48 : (-53640517217/10000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-259765963/50000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-310713179/2000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (9546091/625000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (4648365/1048576) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (4667987/1048576) := imul_nn (4648365/1048576) (4667987/1048576) hT hL49 (by norm_num)
  have hd49 := dtrig _ (4549/1024) (9811/1048576) (by norm_num) hx49
  have hc49 : (-275754887/1000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-644270499/2500000000) := cos_encl2 _ (4549/1024) (isub (-275754887/1000000000) (-644270499/2500000000) (imul_py (-666843453/2500000000) (-1333628527/5000000000) pt267.1 hd49.1 (by norm_num)) (imul_nx (-45087529/5000000000) (45087529/5000000000) pt267.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-150978903/156250000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-9612313369/10000000000) := sin_encl2 _ (4549/1024) (iadd (-150978903/156250000) (-9612313369/10000000000) (imul_py (-301177891/312500000) (-9637270649/10000000000) pt267.2 hd49.1 (by norm_num)) (imul_nx (-155983/62500000) (155983/62500000) pt267.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-393936023/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-362599693/10000000000) := imul_px (-393936023/10000000000) (-362599693/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-345095047/2500000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-676234183/5000000000) := imul_px (-345095047/2500000000) (-676234183/5000000000) hp49 hs49 (by norm_num)
  have hS49 : (-1350861331/250000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-52315792293/10000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-2933946083/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-119973091/1000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp269 rp270 h1 h2
  have hx50 : (4672495/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4691985/1048576) := imul_nn (4672495/1048576) (4691985/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9145/2048) (9745/1048576) (by norm_num) hx50
  have hc50 : (-2535627033/10000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-294411753/1250000000) := cos_encl2 _ (9145/2048) (isub (-2535627033/10000000000) (-294411753/1250000000) (imul_py (-1222756667/5000000000) (-2445407723/10000000000) pt268.1 hd50.1 (by norm_num)) (imul_nx (-90113699/10000000000) (90113699/10000000000) pt268.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-4859545493/5000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-4836608607/5000000000) := sin_encl2 _ (9145/2048) (iadd (-4859545493/5000000000) (-4836608607/5000000000) (imul_py (-969636347/1000000000) (-969594473/1000000000) pt268.2 hd50.1 (by norm_num)) (imul_nx (-5681879/2500000000) (5681879/2500000000) pt268.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-358592171/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-164018559/5000000000) := imul_px (-358592171/10000000000) (-164018559/5000000000) hp50 hc50 (by norm_num)
  have hi50 : (-343622099/2500000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-33681297/250000000) := imul_px (-343622099/2500000000) (-33681297/250000000) hp50 hs50 (by norm_num)
  have hS50 : (-54393045411/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-52643829411/10000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-4308434479/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-254698279/1000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have e1 := imul_nx (13058137373/5000000000) (13598261353/5000000000) hM hS50 (by norm_num)
  have e2 := imul_px (-153992873/312500000) (-362646573/1250000000) hT hI50 (by norm_num)
  have e3 := icmul (-358592171/200000000) (-164018559/100000000) (((50:ℕ)):ℝ) (by positivity) hr50 (by norm_num)
  have hPR : (162944713/500000000) ≤ PRe 50 σ t ∧ PRe 50 σ t ≤ (3946747111/5000000000) := iadd (162944713/500000000) (3946747111/5000000000) (iadd (2118850281/1000000000) (12147675061/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-62212045689/10000000000) (-29982305969/5000000000) hT hS50 (by norm_num)
  have f2 := imul_nx (1263542243/10000000000) (53855431/250000000) hM hI50 (by norm_num)
  have f3 := icmul (-343622099/50000000) (-33681297/5000000) (((50:ℕ)):ℝ) (by positivity) hi50 (by norm_num)
  have hPI : (2996331071/10000000000) ≤ PIm 50 σ t ∧ PIm 50 σ t ≤ (7496265619/10000000000) := isub (2996331071/10000000000) (7496265619/10000000000) (isub (-64366262929/10000000000) (-61228154181/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (162944713/500000000)^2 ≤ PRe 50 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2996331071/10000000000)^2 ≤ PIm 50 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 50 σ t (1/2) (129/256) (183/160) (2372659/16777216) (162944713/500000000) (2996331071/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp50.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨40, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp144 rp145 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt220.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt220.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2468056583/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4967276593/10000000000) := imul_nn (2468056583/5000000000) (4967276593/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1248020753/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1004639953/2000000000) := imul_nn (1248020753/2500000000) (1004639953/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7468056583/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14967276593/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1248020753/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1004639953/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp146 rp147 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1769399877/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (361154571/2000000000) := imul_nn (1769399877/10000000000) (361154571/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1358608791/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5467258649/10000000000) := imul_nn (1358608791/2500000000) (5467258649/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16705513043/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2096631181/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (325828693/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5245229207/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp148 rp149 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-75422571/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-40950987/10000000000) := imul_px (-75422571/10000000000) (-40950987/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (197822799/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4972857539/10000000000) := imul_nn (197822799/400000000) (4972857539/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2078761309/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16732098461/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15372088151/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15463315953/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt223.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1185389169/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1144874531/10000000000) := imul_px (-1185389169/10000000000) (-1144874531/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1064064831/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2146104903/5000000000) := imul_nn (1064064831/2500000000) (2146104903/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15444701303/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1558722393/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (785133899/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19755525759/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp152 rp153 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt224.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt224.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-933391419/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1822202571/10000000000) := imul_px (-933391419/5000000000) (-1822202571/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3573535413/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (144598867/400000000) := imul_nn (3573535413/10000000000) (144598867/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2715583693/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13765021359/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2900235361/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11685248717/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-228521613/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2240162603/10000000000) := imul_px (-228521613/1000000000) (-2240162603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1476023627/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (748964963/2500000000) := imul_nn (1476023627/5000000000) (748964963/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2258540467/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2881214689/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13076965071/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13183178643/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp156 rp157 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt226.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1267197097/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2490068897/10000000000) := imul_px (-1267197097/5000000000) (-2490068897/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2404348239/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2448819827/10000000000) := imul_nn (2404348239/10000000000) (2448819827/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8758308141/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9034789859/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28558278381/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28815177113/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt227.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt227.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1336664731/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-657504517/2500000000) := imul_px (-1336664731/5000000000) (-657504517/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1926463191/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1971130579/10000000000) := imul_nn (1926463191/10000000000) (1971130579/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6084978679/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6404771791/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7621185393/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7696576923/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp160 rp161 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt228.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1369471053/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2697200237/10000000000) := imul_px (-1369471053/5000000000) (-2697200237/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1509567481/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (776989111/5000000000) := imul_nn (1509567481/10000000000) (776989111/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3346036573/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1853785777/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31994309053/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16170142957/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2752421747/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-27132491/100000000) := imul_px (-2752421747/10000000000) (-27132491/100000000) hp11 hc11 (by norm_num)
  have hi11 : (574811027/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (238436319/2000000000) := imul_nn (574811027/5000000000) (238436319/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (296807413/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (497161227/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33143931107/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33532467509/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1365950147/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2695316051/10000000000) := imul_px (-1365950147/5000000000) (-2695316051/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (20863479/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (875211549/10000000000) := imul_nn (20863479/250000000) (875211549/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-534571367/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1700993597/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33978470267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17203839529/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp166 rp167 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt231.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-524776/1953125) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2652979869/10000000000) := imul_px (-524776/1953125) (-2652979869/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (22429593/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (299558507/5000000000) := imul_nn (22429593/400000000) (299558507/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1206284647/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2176986733/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8634802523/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4375849509/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt232.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt232.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-262521493/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2594038907/10000000000) := imul_px (-262521493/1000000000) (-2594038907/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (321654463/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (71520007/2000000000) := imul_nn (321654463/10000000000) (71520007/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3725176759/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6948012373/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6972172911/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35364396107/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt233.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt233.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2552373551/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2523788239/10000000000) := imul_px (-2552373551/10000000000) (-2523788239/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (27962249/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (29255147/2000000000) := imul_nn (27962249/2500000000) (29255147/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10002727069/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2367950153/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34972713551/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17755335921/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp172 rp173 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt234.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-154549669/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2445360021/10000000000) := imul_px (-154549669/625000000) (-2445360021/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-18271577/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-5002603/1250000000) := imul_px (-18271577/2500000000) (-5002603/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-12475521773/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11917160633/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34899627243/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17735325509/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp174 rp175 h1 h2
  have hx17 : (3383971/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3397981/1048576) := imul_nn (3383971/1048576) (3397981/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6623/2048) (7005/1048576) (by norm_num) hx17
  have hc17 : (-4981798099/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621941257/625000000) := cos_encl2 _ (6623/2048) (isub (-4981798099/5000000000) (-621941257/625000000) (imul_py (-9957439253/10000000000) (-9957217057/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_nx (-1231389/2000000000) (1231389/2000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-61759467/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-171017957/2000000000) := sin_encl2 _ (6623/2048) (iadd (-61759467/625000000) (-171017957/2000000000) (imul_py (-14400483/156250000) (-184322069/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-831507/125000000) (831507/125000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-37342683/156250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-295081359/1250000000) := imul_px (-37342683/156250000) (-295081359/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-237024313/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-50712397/2500000000) := imul_px (-237024313/10000000000) (-50712397/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-2973090697/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2855562301/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3466260293/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3526780143/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp176 rp177 h1 h2
  have hx18 : (3452241/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3466927/1048576) := imul_nn (3452241/1048576) (3466927/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6757/2048) (7343/1048576) (by norm_num) hx18
  have hc18 : (-4943436561/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4932316093/5000000000) := cos_encl2 _ (6757/2048) (isub (-4943436561/5000000000) (-4932316093/5000000000) (imul_py (-2468968433/2500000000) (-1234453947/1250000000) pt236.1 hd18.1 (by norm_num)) (imul_nx (-1099939/1000000000) (1099939/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-819932647/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1501508639/10000000000) := sin_encl2 _ (6757/2048) (iadd (-819932647/5000000000) (-1501508639/10000000000) (imul_py (-98169139/625000000) (-1570667709/10000000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-6915907/1000000000) (6915907/1000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1152098479/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-284149947/1250000000) := imul_px (-1152098479/5000000000) (-284149947/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-191090377/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-346006697/10000000000) := imul_px (-191090377/5000000000) (-346006697/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17169650443/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16551011081/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1071263193/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34921794733/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp178 rp179 h1 h2
  have hx19 : (3516819/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3531373/1048576) := imul_nn (3516819/1048576) (3531373/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6883/2048) (7277/1048576) (by norm_num) hx19
  have hc19 : (-1955141697/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-19033761/19531250) := cos_encl2 _ (6883/2048) (isub (-1955141697/2000000000) (-19033761/19531250) (imul_py (-4880307291/5000000000) (-1952075907/2000000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-15093903/10000000000) (15093903/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-448537307/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2107159013/10000000000) := sin_encl2 _ (6883/2048) (iadd (-448537307/2000000000) (-2107159013/10000000000) (imul_py (-1087474481/5000000000) (-1087448293/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-67737573/10000000000) (67737573/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2217055759/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-546219509/2500000000) := imul_px (-2217055759/10000000000) (-546219509/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-254312059/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-236210903/5000000000) := imul_px (-254312059/5000000000) (-236210903/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9693353101/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18735889117/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16885899029/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34449372927/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp180 rp181 h1 h2
  have hx20 : (3578083/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3592989/1048576) := imul_nn (3578083/1048576) (3592989/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7003/2048) (7453/1048576) (by norm_num) hx20
  have hc20 : (-60224961/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2399190163/2500000000) := cos_encl2 _ (7003/2048) (isub (-60224961/62500000) (-2399190163/2500000000) (imul_py (-9616498663/10000000000) (-9616255749/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-19495097/10000000000) (19495097/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2811151821/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2674379493/10000000000) := sin_encl2 _ (7003/2048) (iadd (-2811151821/10000000000) (-2674379493/10000000000) (imul_py (-2742800299/10000000000) (-548546203/2000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-34175761/5000000000) (34175761/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-532402047/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2096259731/10000000000) := imul_px (-532402047/2500000000) (-2096259731/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-31064009/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-116835133/2000000000) := imul_px (-31064009/500000000) (-116835133/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2151631439/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1302009303/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16575258939/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16932598631/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp182 rp183 h1 h2
  have hx21 : (1818179/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1825725/524288) := imul_nn (1818179/524288) (1825725/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7117/2048) (3773/524288) (by norm_num) hx21
  have hc21 : (-9472565631/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4712602477/5000000000) := cos_encl2 _ (7117/2048) (isub (-9472565631/10000000000) (-4712602477/5000000000) (imul_py (-9449007631/10000000000) (-4724381477/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-11779/5000000) (11779/5000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3341568209/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-641097053/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3341568209/10000000000) (-641097053/2000000000) (imul_py (-3273569121/10000000000) (-3273484353/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-4249943/625000000) (4249943/625000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-408529439/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-251050433/1250000000) := imul_px (-408529439/2000000000) (-251050433/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-360284911/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-683052277/10000000000) := imul_px (-360284911/5000000000) (-683052277/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4711792317/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2855069039/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (4053743507/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6636428997/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp184 rp185 h1 h2
  have hx22 : (3691921/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3707503/1048576) := imul_nn (3691921/1048576) (3707503/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3613/1024) (7791/1048576) (by norm_num) hx22
  have hc22 : (-4644752689/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2308300803/2500000000) := cos_encl2 _ (3613/1024) (isub (-4644752689/5000000000) (-2308300803/2500000000) (imul_py (-4630741059/5000000000) (-1157653309/1250000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-1401163/500000000) (1401163/500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3840411193/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-92567001/250000000) := sin_encl2 _ (3613/1024) (iadd (-3840411193/10000000000) (-92567001/250000000) (imul_py (-3771597671/10000000000) (-1885746781/5000000000) pt240.2 hd22.1 (by norm_num)) (imul_nx (-34406761/5000000000) (34406761/5000000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-489190229/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1921556359/10000000000) := imul_px (-489190229/2500000000) (-1921556359/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-808952277/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-770578553/10000000000) := imul_px (-808952277/10000000000) (-770578553/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25515722501/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24762108671/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (31620995779/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1012861451/312500000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp186 rp187 h1 h2
  have hx23 : (1872507/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1880453/524288) := imul_nn (1872507/524288) (1880453/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3665/1024) (3973/524288) (by norm_num) hx23
  have hc23 : (-1136275681/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-180514653/200000000) := cos_encl2 _ (3665/1024) (isub (-1136275681/1250000000) (-180514653/200000000) (imul_py (-9058099089/10000000000) (-9057839009/10000000000) pt241.1 hd23.1 (by norm_num)) (imul_nx (-32106359/10000000000) (32106359/10000000000) pt241.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1076371151/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-833616057/2000000000) := sin_encl2 _ (3665/1024) (iadd (-1076371151/2500000000) (-833616057/2000000000) (imul_py (-423684327/1000000000) (-4236721619/10000000000) pt241.2 hd23.1 (by norm_num)) (imul_nx (-34320667/5000000000) (34320667/5000000000) pt241.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-187236641/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-367290567/2000000000) := imul_px (-187236641/1000000000) (-367290567/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-221706891/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-424036649/5000000000) := imul_px (-221706891/2500000000) (-424036649/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27388088911/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13299280753/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6146833643/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15781746567/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp188 rp189 h1 h2
  have hx24 : (948957/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (952867/262144) := imul_nn (948957/262144) (952867/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7429/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-8877613911/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8807718879/10000000000) := cos_encl2 _ (7429/2048) (isub (-8877613911/10000000000) (-8807718879/10000000000) (imul_py (-176855787/200000000) (-110531793/125000000) pt242.1 hd24.1 (by norm_num)) (imul_nx (-34824561/10000000000) (34824561/10000000000) pt242.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4735537781/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-920702719/2000000000) := sin_encl2 _ (7429/2048) (iadd (-4735537781/10000000000) (-920702719/2000000000) (imul_py (-4669590617/10000000000) (-4669460759/10000000000) pt242.2 hd24.1 (by norm_num)) (imul_nx (-16486791/2500000000) (16486791/2500000000) pt242.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-357955897/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-219222269/1250000000) := imul_px (-357955897/2000000000) (-219222269/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (-954712433/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-7333151/80000000) := imul_px (-954712433/10000000000) (-7333151/80000000) hp24 hs24 (by norm_num)
  have hS24 : (-7294467099/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14176169829/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (14889727891/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (30646849259/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp190 rp191 h1 h2
  have hx25 : (3844149/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3860427/1048576) := imul_nn (3844149/1048576) (3860427/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1881/512) (8139/1048576) (by norm_num) hx25
  have hc25 : (-2164034247/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4288549823/5000000000) := cos_encl2 _ (1881/512) (isub (-2164034247/2500000000) (-4288549823/5000000000) (imul_py (-8616748103/10000000000) (-8616488531/10000000000) pt243.1 hd25.1 (by norm_num)) (imul_nx (-7877777/2000000000) (7877777/2000000000) pt243.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-642686423/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5007572887/10000000000) := sin_encl2 _ (1881/512) (iadd (-642686423/1250000000) (-5007572887/10000000000) (imul_py (-507460857/1000000000) (-5074455701/10000000000) pt243.2 hd25.1 (by norm_num)) (imul_nx (-33441407/5000000000) (33441407/5000000000) pt243.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-213699597/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-334563621/2000000000) := imul_px (-213699597/1250000000) (-334563621/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-507725161/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-97664233/1000000000) := imul_px (-507725161/5000000000) (-97664233/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7721866293/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30025157763/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1438200273/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (29670206929/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp192 rp193 h1 h2
  have hx26 : (486415/131072) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (488433/131072) := imul_nn (486415/131072) (488433/131072) hT hL26 (by norm_num)
  have hd26 := dtrig _ (119/32) (1009/131072) (by norm_num) hx26
  have hc26 : (-8422175099/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1667583761/2000000000) := cos_encl2 _ (119/32) (isub (-8422175099/10000000000) (-1667583761/2000000000) (imul_py (-1676034221/2000000000) (-8379922799/10000000000) pt244.1 hd26.1 (by norm_num)) (imul_nx (-21001997/5000000000) (21001997/5000000000) pt244.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-345059411/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2695883397/5000000000) := sin_encl2 _ (119/32) (iadd (-345059411/625000000) (-2695883397/5000000000) (imul_py (-5456439523/10000000000) (-5456277847/10000000000) pt244.2 hd26.1 (by norm_num)) (imul_nx (-64511053/10000000000) (64511053/10000000000) pt244.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1630837303/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-79705119/500000000) := imul_px (-1630837303/10000000000) (-79705119/500000000) hp26 hc26 (by norm_num)
  have hi26 : (-213811089/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1030836169/10000000000) := imul_px (-213811089/2000000000) (-1030836169/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-1300732099/400000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31619260143/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5538990003/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (715984269/250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp194 rp195 h1 h2
  have hx27 : (3936169/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3952727/1048576) := imul_nn (3936169/1048576) (3952727/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (963/256) (8279/1048576) (by norm_num) hx27
  have hc27 : (-2045983849/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4045957311/5000000000) := cos_encl2 _ (963/256) (isub (-2045983849/2500000000) (-4045957311/5000000000) (imul_py (-4069025919/5000000000) (-406889909/500000000) pt245.1 hd27.1 (by norm_num)) (imul_nx (-22941779/5000000000) (22941779/5000000000) pt245.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5875631573/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5746942951/10000000000) := sin_encl2 _ (963/256) (iadd (-5875631573/10000000000) (-5746942951/10000000000) (imul_py (-5811377831/10000000000) (-5811196693/10000000000) pt245.2 hd27.1 (by norm_num)) (imul_nx (-32126871/5000000000) (32126871/5000000000) pt245.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1554853073/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-18971279/125000000) := imul_px (-1554853073/10000000000) (-18971279/125000000) hp27 hc27 (by norm_num)
  have hi27 : (-279075511/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-538942207/5000000000) := imul_px (-279075511/2500000000) (-538942207/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-8518288887/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33136962463/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (26578647971/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (13780743173/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp196 rp197 h1 h2
  have hx28 : (3979593/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3996343/1048576) := imul_nn (3979593/1048576) (3996343/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7789/2048) (8375/1048576) (by norm_num) hx28
  have hc28 : (-992373821/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-392029689/500000000) := cos_encl2 _ (7789/2048) (isub (-992373821/1250000000) (-392029689/500000000) (imul_py (-1972479501/2500000000) (-986208293/1250000000) pt246.1 hd28.1 (by norm_num)) (imul_nx (-12268141/2500000000) (12268141/2500000000) pt246.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-775881777/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6080824339/10000000000) := sin_encl2 _ (7789/2048) (iadd (-775881777/1250000000) (-6080824339/10000000000) (imul_py (-384002329/625000000) (-6143841291/10000000000) pt246.2 hd28.1 (by norm_num)) (imul_nx (-7877119/1250000000) (7877119/1250000000) pt246.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-740463529/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1443655921/10000000000) := imul_px (-740463529/5000000000) (-1443655921/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-578927161/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1119636893/10000000000) := imul_px (-578927161/5000000000) (-1119636893/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17777041303/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-2161288649/625000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (25420793649/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (26441849453/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp198 rp199 h1 h2
  have hx29 : (1005369/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1009607/262144) := imul_nn (1005369/262144) (1009607/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7871/2048) (2119/262144) (by norm_num) hx29
  have hc29 : (-3844918129/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-47407699/62500000) := cos_encl2 _ (7871/2048) (isub (-3844918129/5000000000) (-47407699/62500000) (imul_py (-1909414703/2500000000) (-3818704643/5000000000) pt247.1 hd29.1 (by norm_num)) (imul_nx (-26088723/5000000000) (26088723/5000000000) pt247.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1629167857/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3196492451/5000000000) := sin_encl2 _ (7871/2048) (iadd (-1629167857/2500000000) (-3196492451/5000000000) (imul_py (-806866701/1250000000) (-3227361361/5000000000) pt247.2 hd29.1 (by norm_num)) (imul_nx (-3086891/500000000) (3086891/500000000) pt247.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1409308327/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-5359257/39062500) := imul_px (-1409308327/10000000000) (-5359257/39062500) hp29 hc29 (by norm_num)
  have hi29 : (-149287953/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-144540443/1250000000) := imul_px (-149287953/1250000000) (-144540443/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-36963390933/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-2247036761/625000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (969059601/400000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (25285525909/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp200 rp201 h1 h2
  have hx30 : (126949/32768) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (127483/32768) := imul_nn (126949/32768) (127483/32768) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7951/2048) (267/32768) (by norm_num) hx30
  have hc30 : (-1486947409/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1464903897/2000000000) := cos_encl2 _ (7951/2048) (isub (-1486947409/2000000000) (-1464903897/2000000000) (imul_py (-7379750757/10000000000) (-7379505773/10000000000) pt248.1 hd30.1 (by norm_num)) (imul_nx (-3436643/625000000) (3436643/625000000) pt248.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-106381427/156250000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6687924033/10000000000) := sin_encl2 _ (7951/2048) (iadd (-106381427/156250000) (-6687924033/10000000000) (imul_py (-6748279691/10000000000) (-674805567/1000000000) pt248.2 hd30.1 (by norm_num)) (imul_nx (-60131637/10000000000) (60131637/10000000000) pt248.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1339477131/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-325550333/2500000000) := imul_px (-1339477131/10000000000) (-325550333/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-1226635349/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1189023199/10000000000) := imul_px (-1226635349/10000000000) (-1189023199/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1196964627/312500000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9313697377/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (5749963669/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2409650271/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp202 rp203 h1 h2
  have hx31 : (1025309/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1029603/262144) := imul_nn (1025309/262144) (1029603/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8027/2048) (2147/262144) (by norm_num) hx31
  have hc31 : (-7181776853/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7066590247/10000000000) := cos_encl2 _ (8027/2048) (isub (-7181776853/10000000000) (-7066590247/10000000000) (imul_py (-7124303023/10000000000) (-7124064077/10000000000) pt249.1 hd31.1 (by norm_num)) (imul_nx (-5747383/1000000000) (5747383/1000000000) pt249.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7075777911/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-217463883/312500000) := sin_encl2 _ (8027/2048) (iadd (-7075777911/10000000000) (-217463883/312500000) (imul_py (-1754357191/2500000000) (-7017193403/10000000000) pt249.2 hd31.1 (by norm_num)) (imul_nx (-58349147/10000000000) (58349147/10000000000) pt249.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-63634959/500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-38612459/312500000) := imul_px (-63634959/500000000) (-38612459/312500000) hp31 hc31 (by norm_num)
  have hi31 : (-78369679/625000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-60837961/500000000) := imul_px (-78369679/625000000) (-60837961/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-9893891811/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9622597049/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (5436484953/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2287974349/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp204 rp205 h1 h2
  have hx32 : (1034863/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1039249/262144) := imul_nn (1034863/262144) (1039249/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4051/1024) (2193/262144) (by norm_num) hx32
  have hc32 : (-6923445823/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3400754879/5000000000) := cos_encl2 _ (4051/1024) (isub (-6923445823/10000000000) (-3400754879/5000000000) (imul_py (-6862597859/10000000000) (-3431178861/5000000000) pt250.1 hd32.1 (by norm_num)) (imul_nx (-15211991/2500000000) (15211991/2500000000) pt250.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7330975157/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3607950357/5000000000) := sin_encl2 _ (4051/1024) (iadd (-7330975157/10000000000) (-3607950357/5000000000) (imul_py (-3636782597/5000000000) (-7273310677/10000000000) pt250.2 hd32.1 (by norm_num)) (imul_nx (-57409963/10000000000) (57409963/10000000000) pt250.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1207447107/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-585114671/5000000000) := imul_px (-1207447107/10000000000) (-585114671/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-639260057/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1241527109/10000000000) := imul_px (-639260057/5000000000) (-1241527109/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40783014351/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19830308769/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (10233709849/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (21638216381/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp206 rp207 h1 h2
  have hx33 : (4175759/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4193393/1048576) := imul_nn (4175759/1048576) (4193393/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8173/2048) (8817/1048576) (by norm_num) hx33
  have hc33 : (-3334744269/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-6543008073/10000000000) := cos_encl2 _ (8173/2048) (isub (-3334744269/5000000000) (-6543008073/10000000000) (imul_py (-165159127/250000000) (-6606131531/10000000000) pt251.1 hd33.1 (by norm_num)) (imul_nx (-31561729/5000000000) (31561729/5000000000) pt251.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-3781304651/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-931405507/1250000000) := sin_encl2 _ (8173/2048) (iadd (-3781304651/5000000000) (-931405507/1250000000) (imul_py (-3753529687/5000000000) (-14661707/19531250) pt251.2 hd33.1 (by norm_num)) (imul_nx (-6943741/1250000000) (6943741/1250000000) pt251.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1145260509/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-554149223/5000000000) := imul_px (-1145260509/10000000000) (-554149223/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-81163999/625000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-157767691/1250000000) := imul_px (-81163999/625000000) (-157767691/1250000000) hp33 hs33 (by norm_num)
  have hS33 : (-2096413743/500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2548057249/625000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (9584397857/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (20376074853/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp208 rp209 h1 h2
  have hx34 : (1052909/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1057299/262144) := imul_nn (1052909/262144) (1057299/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8243/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6410679717/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1256206573/2000000000) := cos_encl2 _ (8243/2048) (isub (-6410679717/10000000000) (-1256206573/2000000000) (imul_py (-6345967523/10000000000) (-6345745059/10000000000) pt252.1 hd34.1 (by norm_num)) (imul_nx (-32356097/5000000000) (32356097/5000000000) pt252.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-3890785353/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-3837513449/5000000000) := sin_encl2 _ (8243/2048) (iadd (-3890785353/5000000000) (-3837513449/5000000000) (imul_py (-3864217133/5000000000) (-3864081669/5000000000) pt252.2 hd34.1 (by norm_num)) (imul_nx (-1328411/250000000) (1328411/250000000) pt252.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-135547859/1250000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-1047916023/10000000000) := imul_px (-135547859/1250000000) (-1047916023/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-131627259/1000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-256097487/2000000000) := imul_px (-131627259/1000000000) (-256097487/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-10753164433/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41816832007/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (4463130781/2500000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (9547793709/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp210 rp211 h1 h2
  have hx35 : (1061621/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1065995/262144) := imul_nn (1061621/262144) (1065995/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8311/2048) (2187/262144) (by norm_num) hx35
  have hc35 : (-6152107121/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-3009749317/5000000000) := cos_encl2 _ (8311/2048) (isub (-6152107121/10000000000) (-3009749317/5000000000) (imul_py (-243436351/400000000) (-304284849/500000000) pt253.1 hd35.1 (by norm_num)) (imul_nx (-33099173/5000000000) (33099173/5000000000) pt253.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-3992807487/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-7883792489/10000000000) := sin_encl2 _ (8311/2048) (iadd (-3992807487/5000000000) (-7883792489/10000000000) (imul_py (-7934841801/10000000000) (-3967282831/5000000000) pt253.2 hd35.1 (by norm_num)) (imul_nx (-50773173/10000000000) (50773173/10000000000) pt253.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-512777229/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-494803629/5000000000) := imul_px (-512777229/5000000000) (-494803629/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1331199681/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-162012211/1250000000) := imul_px (-1331199681/10000000000) (-162012211/1250000000) hp35 hs35 (by norm_num)
  have hS35 : (-4403821219/1000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-8561287853/2000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (16521323443/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1779948973/1000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp212 rp213 h1 h2
  have hx36 : (1070033/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1074479/262144) := imul_nn (1070033/262144) (1074479/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8377/2048) (2223/262144) (by norm_num) hx36
  have hc36 : (-5895996351/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2878977433/5000000000) := cos_encl2 _ (8377/2048) (isub (-5895996351/10000000000) (-2878977433/5000000000) (imul_py (-364192523/625000000) (-5826870849/10000000000) pt254.1 hd36.1 (by norm_num)) (imul_nx (-68915983/10000000000) (68915983/10000000000) pt254.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4088114911/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-807710949/1000000000) := sin_encl2 _ (8377/2048) (iadd (-4088114911/5000000000) (-807710949/1000000000) (imul_py (-101585197/125000000) (-253953861/312500000) pt254.2 hd36.1 (by norm_num)) (imul_nx (-24707031/5000000000) (24707031/5000000000) pt254.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-484503597/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-116645519/1250000000) := imul_px (-484503597/5000000000) (-116645519/1250000000) hp36 hc36 (by norm_num)
  have hi36 : (-33594091/250000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1309018429/10000000000) := imul_px (-33594091/250000000) (-1309018429/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-5625902423/1250000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43739603417/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (15177559803/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (16490471301/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp214 rp215 h1 h2
  have hx37 : (4312857/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4330727/1048576) := imul_nn (4312857/1048576) (4330727/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8441/2048) (8935/1048576) (by norm_num) hx37
  have hc37 : (-352567533/625000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-687418077/1250000000) := cos_encl2 _ (8441/2048) (isub (-352567533/625000000) (-687418077/1250000000) (imul_py (-2785156843/5000000000) (-2785055729/5000000000) pt255.1 hd37.1 (by norm_num)) (imul_nx (-35383421/5000000000) (35383421/5000000000) pt255.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-66819037/80000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8257147941/10000000000) := sin_encl2 _ (8441/2048) (iadd (-66819037/80000000) (-8257147941/10000000000) (imul_py (-1038114317/1250000000) (-830461303/1000000000) pt255.2 hd37.1 (by norm_num)) (imul_nx (-47465089/10000000000) (47465089/10000000000) pt255.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-914399749/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-439468909/5000000000) := imul_px (-914399749/10000000000) (-439468909/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-676946003/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-659853137/5000000000) := imul_px (-676946003/5000000000) (-659853137/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-45921619133/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8923708247/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (13823667797/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (15170765027/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp216 rp217 h1 h2
  have hx38 : (2172241/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2181295/524288) := imul_nn (2172241/524288) (2181295/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8503/2048) (4527/524288) (by norm_num) hx38
  have hc38 : (-5389513761/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-524305091/1000000000) := cos_encl2 _ (8503/2048) (isub (-5389513761/10000000000) (-524305091/1000000000) (imul_py (-1329095357/2500000000) (-5316183243/10000000000) pt256.1 hd38.1 (by norm_num)) (imul_nx (-73132333/10000000000) (73132333/10000000000) pt256.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-8515620619/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1052936947/1250000000) := sin_encl2 _ (8503/2048) (iadd (-8515620619/10000000000) (-1052936947/1250000000) (imul_py (-1693943193/2000000000) (-846940023/1000000000) pt256.2 hd38.1 (by norm_num)) (imul_nx (-22952327/5000000000) (22952327/5000000000) pt256.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-172391997/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-82670351/1000000000) := imul_px (-172391997/2000000000) (-82670351/1000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1361926983/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-664091717/5000000000) := imul_px (-1361926983/10000000000) (-664091717/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-23391789559/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-9089048949/2000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (6230870407/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (13842581593/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp218 rp219 h1 h2
  have hx39 : (2187867/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2196901/524288) := imul_nn (2187867/524288) (2196901/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2141/512) (4517/524288) (by norm_num) hx39
  have hc39 : (-1027218267/2000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4987298523/10000000000) := cos_encl2 _ (2141/512) (isub (-1027218267/2000000000) (-4987298523/10000000000) (imul_py (-253089443/500000000) (-2530800499/5000000000) pt257.1 hd39.1 (by norm_num)) (imul_nx (-2972099/400000000) (2972099/400000000) pt257.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1733578983/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1716071043/2000000000) := sin_encl2 _ (2141/512) (iadd (-1733578983/2000000000) (-1716071043/2000000000) (imul_py (-539017819/625000000) (-4311982513/5000000000) pt257.2 hd39.1 (by norm_num)) (imul_nx (-43609811/10000000000) (43609811/10000000000) pt257.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-81074777/1000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-155214551/2000000000) := imul_px (-81074777/1000000000) (-155214551/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1368253797/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-667593877/5000000000) := imul_px (-1368253797/10000000000) (-667593877/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-5949290861/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-18488527/4000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (11093487017/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (12507393839/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp271 rp272 h1 h2
  have hx40 : (2202923/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2212053/524288) := imul_nn (2202923/524288) (2212053/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8623/2048) (4565/524288) (by norm_num) hx40
  have hc40 : (-1221899943/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4734756581/10000000000) := cos_encl2 _ (8623/2048) (isub (-1221899943/2500000000) (-4734756581/10000000000) (imul_py (-2405634683/5000000000) (-4811086987/10000000000) pt258.1 hd40.1 (by norm_num)) (imul_nx (-38165203/5000000000) (38165203/5000000000) pt258.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-8808401349/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-8724285147/10000000000) := sin_encl2 _ (8623/2048) (iadd (-8808401349/10000000000) (-8724285147/10000000000) (imul_py (-4383254701/5000000000) (-4383088547/5000000000) pt258.2 hd40.1 (by norm_num)) (imul_nx (-41891947/10000000000) (41891947/10000000000) pt258.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-761742297/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-727362923/10000000000) := imul_px (-761742297/10000000000) (-727362923/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-686403571/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-268048481/2000000000) := imul_px (-686403571/5000000000) (-268048481/2000000000) hp40 hs40 (by norm_num)
  have hS40 : (-9671213837/2000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46948680423/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (77765439/80000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (5583575717/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have e1 := imul_nx (4621510729/2000000000) (11994571849/5000000000) hM hS40 (by norm_num)
  have e2 := imul_nn (69202887/62500000) (12772429453/10000000000) hT hI40 (by norm_num)
  have e3 := icmul (-761742297/250000000) (-727362923/250000000) (((40:ℕ)):ℝ) (by positivity) hr40 (by norm_num)
  have hPR : (742064737/2000000000) ≤ PRe 40 σ t ∧ PRe 40 σ t ≤ (7667056231/10000000000) := iadd (742064737/2000000000) (7667056231/10000000000) (iadd (6836003113/2000000000) (36761573151/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-55307254131/10000000000) (-26738740647/5000000000) hT hS40 (by norm_num)
  have f2 := imul_py (-346247127/625000000) (-38275177/80000000) hM hI40 (by norm_num)
  have f3 := icmul (-686403571/125000000) (-268048481/50000000) (((40:ℕ)):ℝ) (by positivity) hi40 (by norm_num)
  have hPI : (1543419597/5000000000) ≤ PIm 40 σ t ∧ PIm 40 σ t ≤ (3487379209/5000000000) := isub (1543419597/5000000000) (3487379209/5000000000) (isub (-25261428503/5000000000) (-23968763631/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (742064737/2000000000)^2 ≤ PRe 40 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1543419597/5000000000)^2 ≤ PIm 40 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 40 σ t (129/256) (65/128) (183/160) (2614763/16777216) (742064737/2000000000) (1543419597/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp40.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨29, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp273 rp274 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4937253841/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4968577709/10000000000) := imul_nn (4937253841/10000000000) (4968577709/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4963961989/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1248815553/2500000000) := imul_nn (4963961989/10000000000) (1248815553/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14937253841/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14968577709/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4963961989/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1248815553/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp275 rp276 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (17874381/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (456346973/2500000000) := imul_nn (17874381/100000000) (456346973/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1350519523/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1358855067/2500000000) := imul_nn (1350519523/2500000000) (1358855067/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16724691941/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16793965601/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10366040081/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (130383531/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp277 rp278 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-8191187/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-229689/312500000) := imul_px (-8191187/2000000000) (-229689/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4919257789/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4946164793/10000000000) := imul_nn (4919257789/10000000000) (4946164793/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8341868003/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16786615553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1528529787/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15376847273/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp279 rp280 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-573383571/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1106612997/10000000000) := imul_px (-573383571/5000000000) (-1106612997/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (16554849/39062500) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1068396111/2500000000) := imul_nn (16554849/39062500) (1068396111/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (485530277/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3920000639/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9761669607/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19650431717/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp281 rp282 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-911842929/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1780189931/10000000000) := imul_px (-911842929/5000000000) (-1780189931/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3563945301/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3604584687/10000000000) := imul_nn (3563945301/10000000000) (3604584687/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6856641503/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (111198501/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4617456903/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5813754101/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp283 rp284 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-448038177/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2195964963/10000000000) := imul_px (-448038177/2000000000) (-2195964963/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1475311599/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2993652737/10000000000) := imul_nn (1475311599/5000000000) (2993652737/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11473092121/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5851923831/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26037907713/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26248669141/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp285 rp286 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2490246859/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1223161317/5000000000) := imul_px (-2490246859/10000000000) (-1223161317/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2409178789/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2453165069/10000000000) := imul_nn (2409178789/10000000000) (2453165069/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4491422631/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2314381257/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14223543251/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2870183421/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp287 rp288 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-65762493/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2587627259/10000000000) := imul_px (-65762493/250000000) (-2587627259/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1936963029/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (12381439/62500000) := imul_nn (1936963029/10000000000) (12381439/62500000) hp9 hs9 (by norm_num)
  have hS9 : (3176172771/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6669897769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30384049531/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (613657289/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp289 rp290 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2697246557/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-16598667/62500000) := imul_px (-2697246557/10000000000) (-16598667/62500000) hp10 hc10 (by norm_num)
  have hi10 : (305249103/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (62807101/400000000) := imul_nn (305249103/2000000000) (62807101/400000000) hp10 hs10 (by norm_num)
  have hS10 : (731019797/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4014111049/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15955147523/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1290121679/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp291 rp292 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-169604139/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2674655817/10000000000) := imul_px (-169604139/625000000) (-2674655817/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (36537317/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1211437299/10000000000) := imul_nn (36537317/312500000) (1211437299/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (941432761/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5232247/39062500) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3307948919/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16732239637/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp293 rp294 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-539096599/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-664775209/2500000000) := imul_px (-539096599/2000000000) (-664775209/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (335159/3906250) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (179618687/2000000000) := imul_nn (335159/3906250) (179618687/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-877025117/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-329911401/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3393749623/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34362572709/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp295 rp296 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-132651643/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2619158607/10000000000) := imul_px (-132651643/500000000) (-2619158607/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (36701063/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (625522829/10000000000) := imul_nn (36701063/625000000) (625522829/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2203541547/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3938804211/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17262356619/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17494047769/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-324276203/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2562927389/10000000000) := imul_px (-324276203/1250000000) (-2562927389/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (174726621/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (192921707/5000000000) := imul_nn (174726621/5000000000) (192921707/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3500646359/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-16254329/25000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (435927081/125000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4421742369/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp299 rp300 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1261946253/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-623803013/2500000000) := imul_px (-1261946253/5000000000) (-623803013/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (142384031/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (176767407/10000000000) := imul_nn (142384031/10000000000) (176767407/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1190648153/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2249235913/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (35016550511/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35550706359/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp301 rp302 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-9556527/39062500) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-604931837/2500000000) := imul_px (-9556527/39062500) (-604931837/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-10374581/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-8620893/10000000000) := imul_px (-10374581/2500000000) (-8620893/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1496457017/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11416671/10000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34975052187/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17771042733/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp303 rp304 h1 h2
  have hx17 : (1685023/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1692129/524288) := imul_nn (1685023/524288) (1692129/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1649/512) (3553/524288) (by norm_num) hx17
  have hc17 : (-249351989/250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9963139499/10000000000) := cos_encl2 _ (1649/512) (isub (-249351989/250000000) (-9963139499/10000000000) (imul_py (-623045249/625000000) (-398739803/400000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-669447/1250000000) (669447/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-171567187/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-144541099/2000000000) := sin_encl2 _ (1649/512) (iadd (-171567187/2000000000) (-144541099/2000000000) (imul_py (-790279789/10000000000) (-790261641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33778073/5000000000) (33778073/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2366114659/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-467500569/2000000000) := imul_px (-2366114659/10000000000) (-467500569/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-203501303/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-42389403/2500000000) := imul_px (-203501303/10000000000) (-42389403/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-2867554159/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2750834769/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8692887721/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (17686263927/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp305 rp306 h1 h2
  have hx18 : (1719017/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1726231/524288) := imul_nn (1719017/524288) (1726231/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6729/2048) (3607/524288) (by norm_num) hx18
  have hc18 : (-2476575207/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9886314117/10000000000) := cos_encl2 _ (6729/2048) (isub (-2476575207/2500000000) (-9886314117/10000000000) (imul_py (-9896424577/10000000000) (-309255949/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-9876251/10000000000) (9876251/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-150362741/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1367422461/10000000000) := sin_encl2 _ (6729/2048) (iadd (-150362741/1000000000) (-1367422461/10000000000) (imul_py (-1435541923/10000000000) (-358876987/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68085487/10000000000) (68085487/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-142675289/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2252618671/10000000000) := imul_px (-142675289/625000000) (-2252618671/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-173247697/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-1246281/40000000) := imul_px (-173247697/5000000000) (-1246281/40000000) hp18 hs18 (by norm_num)
  have hS18 : (-16620575419/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4001698129/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3442505549/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8765239401/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp307 rp308 h1 h2
  have hx19 : (1751173/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1758587/524288) := imul_nn (1751173/524288) (1758587/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6855/2048) (3707/524288) (by norm_num) hx19
  have hc19 : (-4901935099/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9774759247/10000000000) := cos_encl2 _ (6855/2048) (isub (-4901935099/5000000000) (-9774759247/10000000000) (imul_py (-9789437073/10000000000) (-2447298093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23093/16000000) (23093/16000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2110520569/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-986018151/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2110520569/10000000000) (-986018151/5000000000) (imul_py (-2041303949/10000000000) (-1020626461/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3460831/500000000) (3460831/500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-274751941/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2166424531/10000000000) := imul_px (-274751941/1250000000) (-2166424531/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-118294023/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-437071411/10000000000) := imul_px (-118294023/2500000000) (-437071411/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18818590947/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18173217047/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16975939699/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34623886193/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp309 rp310 h1 h2
  have hx20 : (890823/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (894521/262144) := imul_nn (890823/262144) (894521/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3487/1024) (1849/262144) (by norm_num) hx20
  have hc20 : (-9672755387/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9635747979/10000000000) := cos_encl2 _ (3487/1024) (isub (-9672755387/10000000000) (-9635747979/10000000000) (imul_py (-120679647/125000000) (-4827065803/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-18383627/10000000000) (18383627/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1337227329/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2538198009/10000000000) := sin_encl2 _ (3487/1024) (iadd (-1337227329/5000000000) (-2538198009/10000000000) (imul_py (-2606358751/10000000000) (-651573479/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-68095907/10000000000) (68095907/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-264107807/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1040144553/5000000000) := imul_px (-264107807/1250000000) (-1040144553/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-584192881/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-109595761/2000000000) := imul_px (-584192881/10000000000) (-109595761/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20931453403/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20253506153/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (33367686517/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (8518976847/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp311 rp312 h1 h2
  have hx21 : (3621393/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3636719/1048576) := imul_nn (3621393/1048576) (3636719/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (443/128) (7663/1048576) (by norm_num) hx21
  have hc21 : (-9517356129/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2367804103/2500000000) := cos_encl2 _ (443/128) (isub (-9517356129/10000000000) (-2367804103/2500000000) (imul_py (-4747206519/5000000000) (-9494159503/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-22943091/10000000000) (22943091/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3208831213/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-613995383/2000000000) := sin_encl2 _ (443/128) (iadd (-3208831213/10000000000) (-613995383/2000000000) (imul_py (-1569722991/5000000000) (-1569681073/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-69385231/10000000000) (69385231/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-253505333/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-498587187/2500000000) := imul_px (-253505333/1250000000) (-498587187/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-341883109/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-646443323/10000000000) := imul_px (-341883109/5000000000) (-646443323/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22959496067/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22247854901/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (32683920299/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6685892813/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp313 rp314 h1 h2
  have hx22 : (459591/131072) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (461497/131072) := imul_nn (459591/131072) (461497/131072) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1799/512) (953/131072) (by norm_num) hx22
  have hc22 : (-4671083897/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4644527507/5000000000) := cos_encl2 _ (1799/512) (isub (-4671083897/5000000000) (-4644527507/5000000000) (imul_py (-9315734523/10000000000) (-1863097657/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-26433271/10000000000) (26433271/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3703264603/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1783851289/5000000000) := sin_encl2 _ (1799/512) (iadd (-3703264603/10000000000) (-1783851289/5000000000) (imul_py (-3635531639/10000000000) (-1817717771/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-16933241/2500000000) (16933241/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-194423617/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1909977757/10000000000) := imul_px (-194423617/1000000000) (-1909977757/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-385350657/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-733576511/10000000000) := imul_px (-385350657/5000000000) (-733576511/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24903732237/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12078916329/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6382643797/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (16347943777/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp315 rp316 h1 h2
  have hx23 : (3729161/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3745015/1048576) := imul_nn (3729161/1048576) (3745015/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7299/2048) (7927/1048576) (by norm_num) hx23
  have hc23 : (-4576090153/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-9089940789/10000000000) := cos_encl2 _ (7299/2048) (isub (-4576090153/5000000000) (-9089940789/10000000000) (imul_py (-2280297717/2500000000) (-9120930227/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-15494719/5000000000) (15494719/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-4168207407/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4030181943/10000000000) := sin_encl2 _ (7299/2048) (iadd (-4168207407/10000000000) (-4030181943/10000000000) (imul_py (-1024813311/2500000000) (-2049568053/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-68954163/10000000000) (68954163/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1862183687/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-91350101/500000000) := imul_px (-1862183687/10000000000) (-91350101/500000000) hp23 hc23 (by norm_num)
  have hi23 : (-424050203/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-20250821/250000000) := imul_px (-424050203/5000000000) (-20250821/250000000) hp23 hs23 (by norm_num)
  have hS23 : (-6691478981/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12992417339/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (31065118579/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15942927357/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp317 rp318 h1 h2
  have hx24 : (1890113/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1898175/524288) := imul_nn (1890113/524288) (1898175/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7399/2048) (4031/524288) (by norm_num) hx24
  have hc24 : (-2236285729/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8875074521/10000000000) := cos_encl2 _ (7399/2048) (isub (-2236285729/2500000000) (-8875074521/10000000000) (imul_py (-4455120199/5000000000) (-8909977039/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-17451259/5000000000) (17451259/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2304033901/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-223546023/500000000) := sin_encl2 _ (7399/2048) (iadd (-2304033901/5000000000) (-223546023/500000000) (imul_py (-4539561219/10000000000) (-4539427043/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-68506583/10000000000) (68506583/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-890572231/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1745386809/10000000000) := imul_px (-890572231/5000000000) (-1745386809/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-36702083/400000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-879258599/10000000000) := imul_px (-36702083/400000000) (-879258599/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14273530193/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27730221487/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3768445813/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (6201319223/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp319 rp320 h1 h2
  have hx25 : (3828783/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3845073/1048576) := imul_nn (3828783/1048576) (3845073/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3747/1024) (8145/1048576) (by norm_num) hx25
  have hc25 : (-2182147337/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-540716289/625000000) := cos_encl2 _ (3747/1024) (isub (-2182147337/2500000000) (-540716289/625000000) (imul_py (-8690156071/10000000000) (-8689893901/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-38433277/10000000000) (38433277/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5015349081/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4880195153/10000000000) := sin_encl2 _ (3747/1024) (iadd (-5015349081/10000000000) (-4880195153/10000000000) (imul_py (-154620211/312500000) (-2473848741/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-67502329/10000000000) (67502329/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1702366209/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-16662379/100000000) := imul_px (-1702366209/10000000000) (-16662379/100000000) hp25 hc25 (by norm_num)
  have hi25 : (-978160441/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-58744171/625000000) := imul_px (-978160441/10000000000) (-58744171/625000000) hp25 hs25 (by norm_num)
  have hS25 : (-6049885319/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29396459387/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29169406063/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (30066689379/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp321 rp322 h1 h2
  have hx26 : (3875435/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3891605/1048576) := imul_nn (3875435/1048576) (3891605/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7585/2048) (8085/1048576) (by norm_num) hx26
  have hc26 : (-8502889327/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-263139381/312500000) := cos_encl2 _ (7585/2048) (isub (-8502889327/10000000000) (-263139381/312500000) (imul_py (-4230900263/5000000000) (-8461548993/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-41088801/10000000000) (41088801/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-5394215343/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5263568239/10000000000) := sin_encl2 _ (7585/2048) (iadd (-5394215343/10000000000) (-5263568239/10000000000) (imul_py (-1065794199/2000000000) (-5328812587/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-16311087/2500000000) (16311087/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-406411287/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-317904843/2000000000) := imul_px (-406411287/2500000000) (-317904843/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (-257826477/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-993599991/10000000000) := imul_px (-257826477/2500000000) (-993599991/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-31875071743/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15492991801/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5627620031/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (7268272347/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp323 rp324 h1 h2
  have hx27 : (1960163/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1968413/524288) := imul_nn (1960163/524288) (1968413/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7673/2048) (4125/524288) (by norm_num) hx27
  have hc27 : (-4134914921/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2045019591/2500000000) := cos_encl2 _ (7673/2048) (isub (-4134914921/5000000000) (-2045019591/2500000000) (imul_py (-514067587/625000000) (-4112413407/5000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-894969/200000000) (894969/200000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-2876123399/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-351415247/625000000) := sin_encl2 _ (7673/2048) (iadd (-2876123399/5000000000) (-351415247/625000000) (imul_py (-2843766697/5000000000) (-1421839339/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-16178351/2500000000) (16178351/2500000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-775537093/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-757305971/5000000000) := imul_px (-775537093/5000000000) (-757305971/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1078880907/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-52054047/500000000) := imul_px (-1078880907/10000000000) (-52054047/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-33426145929/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4062574443/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1691201203/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (109500033/39062500) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp325 rp326 h1 h2
  have hx28 : (990801/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (994991/262144) := imul_nn (990801/262144) (994991/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7757/2048) (2095/262144) (by norm_num) hx28
  have hc28 : (-4016531127/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-79365859/100000000) := cos_encl2 _ (7757/2048) (isub (-4016531127/5000000000) (-79365859/100000000) (imul_py (-319398063/400000000) (-7984696579/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-48110679/10000000000) (48110679/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1216765277/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1489001503/2500000000) := sin_encl2 _ (7757/2048) (iadd (-1216765277/2000000000) (-1489001503/2500000000) (imul_py (-3010006161/5000000000) (-240792803/400000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-63814063/10000000000) (63814063/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-295819347/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1442432381/10000000000) := imul_px (-295819347/2000000000) (-1442432381/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1120191461/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-541236247/5000000000) := imul_px (-1120191461/10000000000) (-541236247/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-4363155333/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-1357721117/400000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (25939027787/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (13474767977/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp327 rp328 h1 h2
  have hx29 : (4005259/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4021877/1048576) := imul_nn (4005259/1048576) (4021877/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7839/2048) (8309/1048576) (by norm_num) hx29
  have hc29 : (-7787778291/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-960892531/1250000000) := cos_encl2 _ (7839/2048) (isub (-7787778291/10000000000) (-960892531/1250000000) (imul_py (-7737580733/10000000000) (-3868668903/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-25098779/5000000000) (25098779/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-6396125313/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6273300011/10000000000) := sin_encl2 _ (7839/2048) (iadd (-6396125313/10000000000) (-6273300011/10000000000) (imul_py (-1266962421/2000000000) (-6334613219/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7664151/1250000000) (7664151/1250000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-704303731/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1372233317/10000000000) := imul_px (-704303731/5000000000) (-1372233317/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1156893469/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-139981043/1250000000) := imul_px (-1156893469/10000000000) (-139981043/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-18156925063/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17657630621/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (12391067159/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2582968761/1000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (17243779903/10000000000) (17873223109/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (1757014601/625000000) (229856473/78125000) hT hI29 (by norm_num)
  have e3 := icmul (-20424808199/5000000000) (-39794766193/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4506397121/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (375004273/500000000) := iadd (4506397121/10000000000) (375004273/500000000) (iadd (45356013519/10000000000) (47294851653/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4136374491/1000000000) (-40060749471/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-12713049371/10000000000) (-6050325761/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (-33549910601/10000000000) (-4059450247/1250000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (803127147/2500000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (6202210501/10000000000) := isub (803127147/2500000000) (6202210501/10000000000) (isub (-7315773347/2500000000) (-273477001/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4506397121/10000000000)^2 ≤ PRe 29 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (803127147/2500000000)^2 ≤ PIm 29 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 29 σ t (65/128) (131/256) (729/640) (758641/4194304) (4506397121/10000000000) (803127147/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨22, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp329 rp330 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4923903843/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4955143131/10000000000) := imul_nn (4923903843/10000000000) (4955143131/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2475269887/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4981755481/10000000000) := imul_nn (2475269887/5000000000) (4981755481/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14923903843/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14955143131/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2475269887/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4981755481/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp331 rp332 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1779783783/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1817571089/10000000000) := imul_nn (1779783783/10000000000) (1817571089/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5378944863/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1353036083/2500000000) := imul_nn (5378944863/10000000000) (1353036083/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8351843813/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (838635711/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10329484637/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10393899813/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp333 rp334 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-20367373/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3655177/5000000000) := imul_px (-20367373/5000000000) (-3655177/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4892691121/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1229863063/2500000000) := imul_nn (4892691121/10000000000) (1229863063/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (208286911/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8382701933/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7611087879/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3062670413/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp335 rp336 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-284895041/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-34364927/312500000) := imul_px (-284895041/2500000000) (-34364927/312500000) hp5 hc5 (by norm_num)
  have hi5 : (263217551/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1061700297/2500000000) := imul_nn (263217551/625000000) (1061700297/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3880843179/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7832863101/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9716828287/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19560153253/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp337 rp338 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-452741587/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-883886949/5000000000) := imul_px (-452741587/2500000000) (-883886949/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (221193023/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3579444091/10000000000) := imul_nn (221193023/625000000) (3579444091/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (428512699/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (868622019/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11486372471/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (723112417/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp339 rp340 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-555806779/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-544834097/2500000000) := imul_px (-555806779/2500000000) (-544834097/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2928280101/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (594196681/2000000000) := imul_nn (2928280101/10000000000) (594196681/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2872294813/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2929653979/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25901025043/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26110580749/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp341 rp342 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-617525267/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2426532189/10000000000) := imul_px (-617525267/2500000000) (-2426532189/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1194844417/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (486663853/2000000000) := imul_nn (1194844417/5000000000) (486663853/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1127384773/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9292083727/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28290713877/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14271950007/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp343 rp344 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2608019143/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-128275641/500000000) := imul_px (-2608019143/10000000000) (-128275641/500000000) hp9 hc9 (by norm_num)
  have hi9 : (1920409311/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1964100111/10000000000) := imul_nn (1920409311/10000000000) (1964100111/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6411059041/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6726570907/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7552780797/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (244064001/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp345 rp346 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-267309533/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-82250197/312500000) := imul_px (-267309533/1000000000) (-82250197/312500000) hp10 hc10 (by norm_num)
  have hi10 : (189072403/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (389029527/2500000000) := imul_nn (189072403/1250000000) (389029527/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3737963711/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4094564603/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7930925603/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32064118233/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp347 rp348 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-336045863/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-662429971/2500000000) := imul_px (-336045863/1250000000) (-662429971/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (18098339/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (600071577/5000000000) := imul_nn (18098339/156250000) (600071577/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1049596807/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1444844719/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8220499027/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33264261387/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp349 rp350 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1334722741/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2633414609/10000000000) := imul_px (-1334722741/5000000000) (-2633414609/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (424859457/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (889418137/10000000000) := imul_nn (424859457/5000000000) (889418137/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-64793947/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-118856989/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16865857511/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8538419881/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp351 rp352 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2626583679/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2593047509/10000000000) := imul_px (-2626583679/10000000000) (-2593047509/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (581362883/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (619286733/10000000000) := imul_nn (581362883/10000000000) (619286733/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2123216177/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3781617399/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6862615581/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34772966257/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp353 rp354 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-513520737/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-158540177/625000000) := imul_px (-513520737/2000000000) (-158540177/625000000) hp14 hc14 (by norm_num)
  have hi14 : (172934681/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (76377249/2000000000) := imul_nn (172934681/5000000000) (76377249/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6814036039/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6318260231/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34658947267/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17577426251/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp355 rp356 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2497334713/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2468956257/10000000000) := imul_px (-2497334713/10000000000) (-2468956257/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (704429/50000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (174907363/10000000000) := imul_nn (704429/50000000) (174907363/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-18186271/19531250) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1098402061/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34799833067/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7065951973/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp357 rp358 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2420117487/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2393662411/10000000000) := imul_px (-2420117487/10000000000) (-2393662411/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-5131413/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-8528031/10000000000) := imul_px (-5131413/1250000000) (-8528031/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11731488239/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11180878899/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34758781763/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17660615917/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp359 rp360 h1 h2
  have hx17 : (1685023/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1692129/524288) := imul_nn (1685023/524288) (1692129/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1649/512) (3553/524288) (by norm_num) hx17
  have hc17 : (-249351989/250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9963139499/10000000000) := cos_encl2 _ (1649/512) (isub (-249351989/250000000) (-9963139499/10000000000) (imul_py (-623045249/625000000) (-398739803/400000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-669447/1250000000) (669447/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-171567187/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-144541099/2000000000) := sin_encl2 _ (1649/512) (iadd (-171567187/2000000000) (-144541099/2000000000) (imul_py (-790279789/10000000000) (-790261641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33778073/5000000000) (33778073/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1170036261/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-577943877/2500000000) := imul_px (-1170036261/5000000000) (-577943877/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-201261509/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-33538281/2000000000) := imul_px (-201261509/10000000000) (-33538281/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14071560761/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13492654407/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (17278760127/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (35153540429/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp361 rp362 h1 h2
  have hx18 : (1719017/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1726231/524288) := imul_nn (1719017/524288) (1726231/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6729/2048) (3607/524288) (by norm_num) hx18
  have hc18 : (-2476575207/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9886314117/10000000000) := cos_encl2 _ (6729/2048) (isub (-2476575207/2500000000) (-9886314117/10000000000) (imul_py (-9896424577/10000000000) (-309255949/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-9876251/10000000000) (9876251/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-150362741/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1367422461/10000000000) := sin_encl2 _ (6729/2048) (iadd (-150362741/1000000000) (-1367422461/10000000000) (imul_py (-1435541923/10000000000) (-358876987/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68085487/10000000000) (68085487/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2257175641/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2227328371/10000000000) := imul_px (-2257175641/10000000000) (-2227328371/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-3426053/100000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-30807223/1000000000) := imul_px (-3426053/100000000) (-30807223/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8164368201/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-7859991389/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (17107457477/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34845468199/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp363 rp364 h1 h2
  have hx19 : (1751173/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1758587/524288) := imul_nn (1751173/524288) (1758587/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6855/2048) (3707/524288) (by norm_num) hx19
  have hc19 : (-4901935099/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9774759247/10000000000) := cos_encl2 _ (6855/2048) (isub (-4901935099/5000000000) (-9774759247/10000000000) (imul_py (-9789437073/10000000000) (-2447298093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23093/16000000) (23093/16000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2110520569/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-986018151/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2110520569/10000000000) (-986018151/5000000000) (imul_py (-2041303949/10000000000) (-1020626461/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3460831/500000000) (3460831/500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1086439723/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-267706217/1250000000) := imul_px (-1086439723/5000000000) (-267706217/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-467764941/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-8641463/200000000) := imul_px (-467764941/10000000000) (-8641463/200000000) hp19 hs19 (by norm_num)
  have hS19 : (-2312701981/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8930816257/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (33747150013/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34413395049/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp365 rp366 h1 h2
  have hx20 : (890823/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (894521/262144) := imul_nn (890823/262144) (894521/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3487/1024) (1849/262144) (by norm_num) hx20
  have hc20 : (-9672755387/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9635747979/10000000000) := cos_encl2 _ (3487/1024) (isub (-9672755387/10000000000) (-9635747979/10000000000) (imul_py (-120679647/125000000) (-4827065803/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-18383627/10000000000) (18383627/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1337227329/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2538198009/10000000000) := sin_encl2 _ (3487/1024) (iadd (-1337227329/5000000000) (-2538198009/10000000000) (imul_py (-2606358751/10000000000) (-651573479/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-68095907/10000000000) (68095907/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-261035203/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2056087189/10000000000) := imul_px (-261035203/1250000000) (-2056087189/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-577396439/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-541603663/10000000000) := imul_px (-577396439/10000000000) (-541603663/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-80429287/39062500) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19917719703/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16584876787/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16935895693/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp367 rp368 h1 h2
  have hx21 : (3621393/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3636719/1048576) := imul_nn (3621393/1048576) (3636719/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (443/128) (7663/1048576) (by norm_num) hx21
  have hc21 : (-9517356129/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2367804103/2500000000) := cos_encl2 _ (443/128) (isub (-9517356129/10000000000) (-2367804103/2500000000) (imul_py (-4747206519/5000000000) (-9494159503/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-22943091/10000000000) (22943091/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3208831213/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-613995383/2000000000) := sin_encl2 _ (443/128) (iadd (-3208831213/10000000000) (-613995383/2000000000) (imul_py (-1569722991/5000000000) (-1569681073/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-69385231/10000000000) (69385231/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-626271/3125000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1970770651/10000000000) := imul_px (-626271/3125000) (-1970770651/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-675682753/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-638800777/10000000000) := imul_px (-675682753/10000000000) (-638800777/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-176515349/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-10944245177/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (32494070821/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (33232990609/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp369 rp370 h1 h2
  have hx22 : (459591/131072) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (461497/131072) := imul_nn (459591/131072) (461497/131072) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1799/512) (953/131072) (by norm_num) hx22
  have hc22 : (-4671083897/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4644527507/5000000000) := cos_encl2 _ (1799/512) (isub (-4671083897/5000000000) (-4644527507/5000000000) (imul_py (-9315734523/10000000000) (-1863097657/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-26433271/10000000000) (26433271/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3703264603/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1783851289/5000000000) := sin_encl2 _ (1799/512) (iadd (-3703264603/10000000000) (-1783851289/5000000000) (imul_py (-3635531639/10000000000) (-1817717771/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-16933241/2500000000) (16933241/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-7503521/39062500) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1887054677/10000000000) := imul_px (-7503521/39062500) (-1887054677/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-11897677/156250000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-724772307/10000000000) := imul_px (-11897677/156250000) (-724772307/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-191522391/78125000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23775545031/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (31732619493/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (16254109151/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (1439534953/1250000000) (5985074719/5000000000) hM hS22 (by norm_num)
  have e2 := imul_nn (35996690237/10000000000) (3702889241/1000000000) hT hI22 (by norm_num)
  have e3 := icmul (-82538731/19531250) (-20757601447/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (5253139589/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (3741919477/5000000000) := iadd (5253139589/10000000000) (3741919477/5000000000) (iadd (47512969861/10000000000) (6124880231/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-436311947/156250000) (-13485191947/5000000000) hT hS22 (by norm_num)
  have f2 := imul_py (-3968288367/2500000000) (-7685243783/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-130874447/78125000) (-7972495377/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (211969607/625000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (565469879/1000000000) := isub (211969607/625000000) (565469879/1000000000) (isub (-6276738521/5000000000) (-5548615213/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5253139589/10000000000)^2 ≤ PRe 22 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (211969607/625000000)^2 ≤ PIm 22 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 22 σ t (131/256) (33/64) (729/640) (862417/4194304) (5253139589/10000000000) (211969607/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨32, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp273 rp274 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt220.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt220.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4922766363/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4953845323/10000000000) := imul_nn (4922766363/10000000000) (4953845323/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (622323109/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2504808641/5000000000) := imul_nn (622323109/1250000000) (2504808641/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14922766363/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14953845323/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (622323109/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2504808641/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp275 rp276 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (70472913/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (179804021/1000000000) := imul_nn (70472913/400000000) (179804021/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2705581717/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5443846861/10000000000) := imul_nn (2705581717/5000000000) (5443846861/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4171147297/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16751885533/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5194874153/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10453464143/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp277 rp278 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-18753813/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1272807/312500000) := imul_px (-18753813/2500000000) (-1272807/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4918860629/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4946001639/10000000000) := imul_nn (4918860629/10000000000) (4946001639/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1038098371/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16711155709/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3061721787/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7699732891/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp279 rp280 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt223.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-47118411/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-113769941/1000000000) := imul_px (-47118411/400000000) (-113769941/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4229584629/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1066327577/2500000000) := imul_nn (4229584629/10000000000) (1066327577/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (15431613661/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15573456299/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4884548391/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1966477609/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp281 rp282 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt224.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt224.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-926881353/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1809493397/10000000000) := imul_px (-926881353/5000000000) (-1809493397/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (887152839/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (22435991/62500000) := imul_nn (887152839/2500000000) (22435991/62500000) hp6 hs6 (by norm_num)
  have hS6 : (2715570191/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6881981451/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (577170123/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (465090693/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp283 rp284 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2267911721/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-555799759/2500000000) := imul_px (-2267911721/10000000000) (-555799759/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (18310581/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (594634843/2000000000) := imul_nn (18310581/62500000) (594634843/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (5654969617/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5770381933/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (650412447/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5245541773/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp285 rp286 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt226.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-314236357/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2469924529/10000000000) := imul_px (-314236357/1250000000) (-2469924529/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2384897341/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2429008789/10000000000) := imul_nn (2384897341/10000000000) (2429008789/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4398024189/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9070839337/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28401395221/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14328358827/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp287 rp288 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt227.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt227.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2650482837/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2607541587/10000000000) := imul_px (-2650482837/10000000000) (-2607541587/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1909999383/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (977142519/5000000000) := imul_nn (1909999383/10000000000) (977142519/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (6145565541/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (25853191/40000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7577848651/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7652750673/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp289 rp290 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt228.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-678604197/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1336524701/5000000000) := imul_px (-678604197/2500000000) (-1336524701/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (299210151/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (154006343/1000000000) := imul_nn (299210151/2000000000) (154006343/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (3431148753/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (947562087/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31807445359/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16075533061/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp291 rp292 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-545352067/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-671988411/2500000000) := imul_px (-545352067/2000000000) (-671988411/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1138904197/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1181066633/10000000000) := imul_nn (1138904197/10000000000) (1181066633/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (352194209/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (68893419/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8236587389/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6666426551/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp293 rp294 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2705510747/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2669280123/10000000000) := imul_px (-2705510747/10000000000) (-2669280123/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (826477767/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (866757201/10000000000) := imul_nn (826477767/10000000000) (866757201/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2001122329/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1566985419/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33772827323/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8549722489/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp295 rp296 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt231.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2660067269/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1313265593/5000000000) := imul_px (-2660067269/10000000000) (-1313265593/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (555149571/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (14828607/250000000) := imul_nn (555149571/10000000000) (14828607/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2330594799/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-838703321/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17163988447/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8698008559/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt232.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt232.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-649572721/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-40116167/156250000) := imul_px (-649572721/2500000000) (-40116167/156250000) hp14 hc14 (by norm_num)
  have hi14 : (63671121/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (35393251/1000000000) := imul_nn (63671121/2000000000) (35393251/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3629740241/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6760951293/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34646332499/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17572983373/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp299 rp300 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt233.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt233.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1262757913/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-312153939/1250000000) := imul_px (-1262757913/5000000000) (-312153939/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (55336029/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (144736527/10000000000) := imul_nn (55336029/5000000000) (144736527/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2446249077/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1851636561/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34757004557/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35290703273/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp301 rp302 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt234.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2446157393/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2419018529/10000000000) := imul_px (-2446157393/10000000000) (-2419018529/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-72299011/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-19794859/5000000000) := imul_px (-72299011/10000000000) (-19794859/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12231153701/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5838600667/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17342352773/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7050222711/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp303 rp304 h1 h2
  have hx17 : (3383971/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3397981/1048576) := imul_nn (3383971/1048576) (3397981/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6623/2048) (7005/1048576) (by norm_num) hx17
  have hc17 : (-4981798099/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621941257/625000000) := cos_encl2 _ (6623/2048) (isub (-4981798099/5000000000) (-621941257/625000000) (imul_py (-9957439253/10000000000) (-9957217057/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_nx (-1231389/2000000000) (1231389/2000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-61759467/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-171017957/2000000000) := sin_encl2 _ (6623/2048) (iadd (-61759467/625000000) (-171017957/2000000000) (imul_py (-14400483/156250000) (-184322069/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-831507/125000000) (831507/125000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2363627729/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1167334419/5000000000) := imul_px (-2363627729/10000000000) (-1167334419/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-7325487/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-50154241/2500000000) := imul_px (-7325487/312500000) (-50154241/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-1459478143/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3502967543/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (17225144981/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (35050496591/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp305 rp306 h1 h2
  have hx18 : (3452241/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3466927/1048576) := imul_nn (3452241/1048576) (3466927/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6757/2048) (7343/1048576) (by norm_num) hx18
  have hc18 : (-4943436561/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4932316093/5000000000) := cos_encl2 _ (6757/2048) (isub (-4943436561/5000000000) (-4932316093/5000000000) (imul_py (-2468968433/2500000000) (-1234453947/1250000000) pt236.1 hd18.1 (by norm_num)) (imul_nx (-1099939/1000000000) (1099939/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-819932647/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1501508639/10000000000) := sin_encl2 _ (6757/2048) (iadd (-819932647/5000000000) (-1501508639/10000000000) (imul_py (-98169139/625000000) (-1570667709/10000000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-6915907/1000000000) (6915907/1000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-227832771/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-449535679/2000000000) := imul_px (-227832771/1000000000) (-449535679/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-188945003/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-85530521/2500000000) := imul_px (-188945003/5000000000) (-85530521/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-843655457/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16259548567/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (8518099989/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (34708374507/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp307 rp308 h1 h2
  have hx19 : (3516819/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3531373/1048576) := imul_nn (3516819/1048576) (3531373/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6883/2048) (7277/1048576) (by norm_num) hx19
  have hc19 : (-1955141697/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-19033761/19531250) := cos_encl2 _ (6883/2048) (isub (-1955141697/2000000000) (-19033761/19531250) (imul_py (-4880307291/5000000000) (-1952075907/2000000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-15093903/10000000000) (15093903/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-448537307/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2107159013/10000000000) := sin_encl2 _ (6883/2048) (iadd (-448537307/2000000000) (-2107159013/10000000000) (imul_py (-1087474481/5000000000) (-1087448293/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-67737573/10000000000) (67737573/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2191701707/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2159892159/10000000000) := imul_px (-2191701707/10000000000) (-2159892159/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-251403769/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-233509637/5000000000) := imul_px (-251403769/5000000000) (-233509637/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19064810847/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9209720363/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16784796209/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (34241355233/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp309 rp310 h1 h2
  have hx20 : (3578083/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3592989/1048576) := imul_nn (3578083/1048576) (3592989/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7003/2048) (7453/1048576) (by norm_num) hx20
  have hc20 : (-60224961/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2399190163/2500000000) := cos_encl2 _ (7003/2048) (isub (-60224961/62500000) (-2399190163/2500000000) (imul_py (-9616498663/10000000000) (-9616255749/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-19495097/10000000000) (19495097/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2811151821/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2674379493/10000000000) := sin_encl2 _ (7003/2048) (iadd (-2811151821/10000000000) (-2674379493/10000000000) (imul_py (-2742800299/10000000000) (-548546203/2000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-34175761/5000000000) (34175761/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-526208113/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-103593601/500000000) := imul_px (-526208113/2500000000) (-103593601/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-614052243/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-288689707/5000000000) := imul_px (-614052243/10000000000) (-288689707/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21169643299/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10245656373/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1318221607/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (33663975819/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp311 rp312 h1 h2
  have hx21 : (1818179/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1825725/524288) := imul_nn (1818179/524288) (1825725/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7117/2048) (3773/524288) (by norm_num) hx21
  have hc21 : (-9472565631/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4712602477/5000000000) := cos_encl2 _ (7117/2048) (isub (-9472565631/10000000000) (-4712602477/5000000000) (imul_py (-9449007631/10000000000) (-4724381477/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-11779/5000000) (11779/5000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3341568209/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-641097053/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3341568209/10000000000) (-641097053/2000000000) (imul_py (-3273569121/10000000000) (-3273484353/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-4249943/625000000) (4249943/625000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2018498307/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1984660141/10000000000) := imul_px (-2018498307/10000000000) (-1984660141/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-356025497/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-674977241/10000000000) := imul_px (-356025497/5000000000) (-674977241/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11594070803/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22475972887/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (32243489181/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (16494499289/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp313 rp314 h1 h2
  have hx22 : (3691921/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3707503/1048576) := imul_nn (3691921/1048576) (3707503/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3613/1024) (7791/1048576) (by norm_num) hx22
  have hc22 : (-4644752689/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2308300803/2500000000) := cos_encl2 _ (3613/1024) (isub (-4644752689/5000000000) (-2308300803/2500000000) (imul_py (-4630741059/5000000000) (-1157653309/1250000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-1401163/500000000) (1401163/500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3840411193/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-92567001/250000000) := sin_encl2 _ (3613/1024) (iadd (-3840411193/10000000000) (-92567001/250000000) (imul_py (-3771597671/10000000000) (-1885746781/5000000000) pt240.2 hd22.1 (by norm_num)) (imul_nx (-34406761/5000000000) (34406761/5000000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1933276383/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-237311717/1250000000) := imul_px (-1933276383/10000000000) (-237311717/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-799243443/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-190332507/2500000000) := imul_px (-799243443/10000000000) (-190332507/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-25121417989/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24374466623/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (15722122869/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (644553371/200000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp315 rp316 h1 h2
  have hx23 : (1872507/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1880453/524288) := imul_nn (1872507/524288) (1880453/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3665/1024) (3973/524288) (by norm_num) hx23
  have hc23 : (-1136275681/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-180514653/200000000) := cos_encl2 _ (3665/1024) (isub (-1136275681/1250000000) (-180514653/200000000) (imul_py (-9058099089/10000000000) (-9057839009/10000000000) pt241.1 hd23.1 (by norm_num)) (imul_nx (-32106359/10000000000) (32106359/10000000000) pt241.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1076371151/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-833616057/2000000000) := sin_encl2 _ (3665/1024) (iadd (-1076371151/2500000000) (-833616057/2000000000) (imul_py (-423684327/1000000000) (-4236721619/10000000000) pt241.2 hd23.1 (by norm_num)) (imul_nx (-34320667/5000000000) (34320667/5000000000) pt241.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1849573733/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-907048361/5000000000) := imul_px (-1849573733/10000000000) (-907048361/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-876032041/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-209437313/2500000000) := imul_px (-876032041/10000000000) (-209437313/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-13485495861/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5237712669/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (30568213697/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15694959649/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp317 rp318 h1 h2
  have hx24 : (948957/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (952867/262144) := imul_nn (948957/262144) (952867/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7429/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-8877613911/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8807718879/10000000000) := cos_encl2 _ (7429/2048) (isub (-8877613911/10000000000) (-8807718879/10000000000) (imul_py (-176855787/200000000) (-110531793/125000000) pt242.1 hd24.1 (by norm_num)) (imul_nx (-34824561/10000000000) (34824561/10000000000) pt242.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4735537781/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-920702719/2000000000) := sin_encl2 _ (7429/2048) (iadd (-4735537781/10000000000) (-920702719/2000000000) (imul_py (-4669590617/10000000000) (-4669460759/10000000000) pt242.2 hd24.1 (by norm_num)) (imul_nx (-16486791/2500000000) (16486791/2500000000) pt242.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-88384909/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1732140537/10000000000) := imul_px (-88384909/500000000) (-1732140537/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-942933721/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-113166823/1250000000) := imul_px (-942933721/10000000000) (-113166823/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-14369344951/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13960351941/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3703159997/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (15242292357/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp319 rp320 h1 h2
  have hx25 : (3844149/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3860427/1048576) := imul_nn (3844149/1048576) (3860427/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1881/512) (8139/1048576) (by norm_num) hx25
  have hc25 : (-2164034247/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-4288549823/5000000000) := cos_encl2 _ (1881/512) (isub (-2164034247/2500000000) (-4288549823/5000000000) (imul_py (-8616748103/10000000000) (-8616488531/10000000000) pt243.1 hd25.1 (by norm_num)) (imul_nx (-7877777/2000000000) (7877777/2000000000) pt243.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-642686423/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5007572887/10000000000) := sin_encl2 _ (1881/512) (iadd (-642686423/1250000000) (-5007572887/10000000000) (imul_py (-507460857/1000000000) (-5074455701/10000000000) pt243.2 hd25.1 (by norm_num)) (imul_nx (-33441407/5000000000) (33441407/5000000000) pt243.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1688235581/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-825958131/5000000000) := imul_px (-1688235581/10000000000) (-825958131/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1002762399/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-241109799/2500000000) := imul_px (-1002762399/10000000000) (-241109799/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-30426925483/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1848288759/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (28622517577/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (14760072759/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp321 rp322 h1 h2
  have hx26 : (486415/131072) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (488433/131072) := imul_nn (486415/131072) (488433/131072) hT hL26 (by norm_num)
  have hd26 := dtrig _ (119/32) (1009/131072) (by norm_num) hx26
  have hc26 : (-8422175099/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1667583761/2000000000) := cos_encl2 _ (119/32) (isub (-8422175099/10000000000) (-1667583761/2000000000) (imul_py (-1676034221/2000000000) (-8379922799/10000000000) pt244.1 hd26.1 (by norm_num)) (imul_nx (-21001997/5000000000) (21001997/5000000000) pt244.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-345059411/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-2695883397/5000000000) := sin_encl2 _ (119/32) (iadd (-345059411/625000000) (-2695883397/5000000000) (imul_py (-5456439523/10000000000) (-5456277847/10000000000) pt244.2 hd26.1 (by norm_num)) (imul_nx (-64511053/10000000000) (64511053/10000000000) pt244.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-805106803/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1573942937/10000000000) := imul_px (-805106803/5000000000) (-1573942937/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-527768043/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-50889997/500000000) := imul_px (-527768043/5000000000) (-50889997/500000000) hp26 hs26 (by norm_num)
  have hS26 : (-32037139089/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31146563081/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (27566981491/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (14251172789/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp323 rp324 h1 h2
  have hx27 : (3936169/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (3952727/1048576) := imul_nn (3936169/1048576) (3952727/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (963/256) (8279/1048576) (by norm_num) hx27
  have hc27 : (-2045983849/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4045957311/5000000000) := cos_encl2 _ (963/256) (isub (-2045983849/2500000000) (-4045957311/5000000000) (imul_py (-4069025919/5000000000) (-406889909/500000000) pt245.1 hd27.1 (by norm_num)) (imul_nx (-22941779/5000000000) (22941779/5000000000) pt245.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-5875631573/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5746942951/10000000000) := sin_encl2 _ (963/256) (iadd (-5875631573/10000000000) (-5746942951/10000000000) (imul_py (-5811377831/10000000000) (-5811196693/10000000000) pt245.2 hd27.1 (by norm_num)) (imul_nx (-32126871/5000000000) (32126871/5000000000) pt245.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1534963981/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-749143833/5000000000) := imul_px (-1534963981/10000000000) (-749143833/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-110202273/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-106409597/1000000000) := imul_px (-110202273/1000000000) (-106409597/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (-3357210307/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32644850747/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (26464958761/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3429781201/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp325 rp326 h1 h2
  have hx28 : (3979593/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (3996343/1048576) := imul_nn (3979593/1048576) (3996343/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7789/2048) (8375/1048576) (by norm_num) hx28
  have hc28 : (-992373821/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-392029689/500000000) := cos_encl2 _ (7789/2048) (isub (-992373821/1250000000) (-392029689/500000000) (imul_py (-1972479501/2500000000) (-986208293/1250000000) pt246.1 hd28.1 (by norm_num)) (imul_nx (-12268141/2500000000) (12268141/2500000000) pt246.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-775881777/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6080824339/10000000000) := sin_encl2 _ (7789/2048) (iadd (-775881777/1250000000) (-6080824339/10000000000) (imul_py (-384002329/625000000) (-6143841291/10000000000) pt246.2 hd28.1 (by norm_num)) (imul_nx (-7877119/1250000000) (7877119/1250000000) pt246.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1461775679/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-712493161/5000000000) := imul_px (-1461775679/10000000000) (-712493161/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-571440463/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1105157563/10000000000) := imul_px (-571440463/5000000000) (-1105157563/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35033878749/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34069837069/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5064415567/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5266618409/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp327 rp328 h1 h2
  have hx29 : (1005369/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1009607/262144) := imul_nn (1005369/262144) (1009607/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (7871/2048) (2119/262144) (by norm_num) hx29
  have hc29 : (-3844918129/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-47407699/62500000) := cos_encl2 _ (7871/2048) (isub (-3844918129/5000000000) (-47407699/62500000) (imul_py (-1909414703/2500000000) (-3818704643/5000000000) pt247.1 hd29.1 (by norm_num)) (imul_nx (-26088723/5000000000) (26088723/5000000000) pt247.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1629167857/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3196492451/5000000000) := sin_encl2 _ (7871/2048) (iadd (-1629167857/2500000000) (-3196492451/5000000000) (imul_py (-806866701/1250000000) (-3227361361/5000000000) pt247.2 hd29.1 (by norm_num)) (imul_nx (-3086891/500000000) (3086891/500000000) pt247.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-347723071/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1354041621/10000000000) := imul_px (-347723071/2500000000) (-1354041621/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-58934857/500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-285303331/2500000000) := imul_px (-58934857/500000000) (-285303331/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-36424771033/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-3542387869/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4828676139/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (25191878721/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp371 rp372 h1 h2
  have hx30 : (126949/32768) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (127483/32768) := imul_nn (126949/32768) (127483/32768) hT hL30 (by norm_num)
  have hd30 := dtrig _ (7951/2048) (267/32768) (by norm_num) hx30
  have hc30 : (-1486947409/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1464903897/2000000000) := cos_encl2 _ (7951/2048) (isub (-1486947409/2000000000) (-1464903897/2000000000) (imul_py (-7379750757/10000000000) (-7379505773/10000000000) pt248.1 hd30.1 (by norm_num)) (imul_nx (-3436643/625000000) (3436643/625000000) pt248.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-106381427/156250000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6687924033/10000000000) := sin_encl2 _ (7951/2048) (iadd (-106381427/156250000) (-6687924033/10000000000) (imul_py (-6748279691/10000000000) (-674805567/1000000000) pt248.2 hd30.1 (by norm_num)) (imul_nx (-60131637/10000000000) (60131637/10000000000) pt248.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1321798753/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1285014669/10000000000) := imul_px (-1321798753/10000000000) (-1285014669/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-605223127/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1173330279/10000000000) := imul_px (-605223127/5000000000) (-1173330279/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-18873284893/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36708893359/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (22932934441/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (12009274221/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp373 rp374 h1 h2
  have hx31 : (1025309/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1029603/262144) := imul_nn (1025309/262144) (1029603/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8027/2048) (2147/262144) (by norm_num) hx31
  have hc31 : (-7181776853/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7066590247/10000000000) := cos_encl2 _ (8027/2048) (isub (-7181776853/10000000000) (-7066590247/10000000000) (imul_py (-7124303023/10000000000) (-7124064077/10000000000) pt249.1 hd31.1 (by norm_num)) (imul_nx (-5747383/1000000000) (5747383/1000000000) pt249.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7075777911/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-217463883/312500000) := sin_encl2 _ (8027/2048) (iadd (-7075777911/10000000000) (-217463883/312500000) (imul_py (-1754357191/2500000000) (-7017193403/10000000000) pt249.2 hd31.1 (by norm_num)) (imul_nx (-58349147/10000000000) (58349147/10000000000) pt249.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-251148259/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1219135181/10000000000) := imul_px (-251148259/2000000000) (-1219135181/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-309301817/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-75034171/625000000) := imul_px (-309301817/2500000000) (-75034171/625000000) hp31 hs31 (by norm_num)
  have hS31 : (-39002311081/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1896401427/500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (21695727173/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (11409000853/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp375 rp376 h1 h2
  have hx32 : (1034863/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1039249/262144) := imul_nn (1034863/262144) (1039249/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4051/1024) (2193/262144) (by norm_num) hx32
  have hc32 : (-6923445823/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3400754879/5000000000) := cos_encl2 _ (4051/1024) (isub (-6923445823/10000000000) (-3400754879/5000000000) (imul_py (-6862597859/10000000000) (-3431178861/5000000000) pt250.1 hd32.1 (by norm_num)) (imul_nx (-15211991/2500000000) (15211991/2500000000) pt250.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7330975157/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3607950357/5000000000) := sin_encl2 _ (4051/1024) (iadd (-7330975157/10000000000) (-3607950357/5000000000) (imul_py (-3636782597/5000000000) (-7273310677/10000000000) pt250.2 hd32.1 (by norm_num)) (imul_nx (-57409963/10000000000) (57409963/10000000000) pt250.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1191211037/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-46179731/400000000) := imul_px (-1191211037/10000000000) (-46179731/400000000) hp32 hc32 (by norm_num)
  have hi32 : (-630664177/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1224832301/10000000000) := imul_px (-630664177/5000000000) (-1224832301/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20096761059/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7816504363/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (20434398819/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (4318633881/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (4770815651/2500000000) (1236421823/625000000) hM hS32 (by norm_num)
  have e2 := imul_nn (5819014351/2500000000) (24697187507/10000000000) hT hI32 (by norm_num)
  have e3 := icmul (-1191211037/312500000) (-46179731/12500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (530070853/1250000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (12057843/16000000) := iadd (530070853/1250000000) (12057843/16000000) (iadd (5294915001/1250000000) (1779197467/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-45971340923/10000000000) (-11129358751/2500000000) hT hS32 (by norm_num)
  have f2 := imul_py (-10627888067/10000000000) (-4988866899/5000000000) hM hI32 (by norm_num)
  have f3 := icmul (-630664177/156250000) (-1224832301/312500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (3201026507/10000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (6472960391/10000000000) := isub (3201026507/10000000000) (6472960391/10000000000) (isub (-287948857/80000000) (-33889546937/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (530070853/1250000000)^2 ≤ PRe 32 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3201026507/10000000000)^2 ≤ PIm 32 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 32 σ t (65/128) (131/256) (183/160) (1443299/8388608) (530070853/1250000000) (3201026507/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp329 rp330 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt220.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt220.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2454727769/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (247022529/500000000) := imul_nn (2454727769/5000000000) (247022529/500000000) hp2 hc2 (by norm_num)
  have hi2 : (4965123117/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (624508967/1250000000) := imul_nn (4965123117/10000000000) (624508967/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7454727769/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (747022529/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4965123117/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (624508967/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp331 rp332 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1754278201/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (447585129/2500000000) := imul_nn (1754278201/10000000000) (447585129/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5387991299/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5420534841/10000000000) := imul_nn (5387991299/10000000000) (5420534841/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16663733739/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2091348887/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (647069651/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10416606577/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp333 rp334 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-1865253/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-40509861/10000000000) := imul_px (-1865253/250000000) (-40509861/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4892296107/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4919289979/10000000000) := imul_nn (4892296107/10000000000) (4919289979/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16589123619/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3338056247/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15245410523/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3833974139/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp335 rp336 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt223.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-292644451/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1130569253/10000000000) := imul_px (-292644451/2500000000) (-1130569253/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (42030771/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4238578907/10000000000) := imul_nn (42030771/100000000) (4238578907/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3083709163/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7779855991/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19448487623/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19574475463/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp337 rp338 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt224.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt224.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-920416711/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-898436493/5000000000) := imul_px (-920416711/5000000000) (-898436493/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (352386137/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3564721371/10000000000) := imul_nn (352386137/1000000000) (3564721371/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13577712393/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3440709749/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22972348993/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11569598417/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp339 rp340 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1125369019/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-441272847/2000000000) := imul_px (-1125369019/5000000000) (-441272847/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2907508353/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (737664989/2500000000) := imul_nn (2907508353/10000000000) (737664989/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2265394871/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11556474761/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12939928673/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2608985679/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp341 rp342 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt226.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-623388447/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-612485787/2500000000) := imul_px (-623388447/2500000000) (-612485787/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (118280191/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1204679203/5000000000) := imul_nn (118280191/500000000) (1204679203/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8833420567/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9106531613/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14122730583/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7124803799/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp343 rp344 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt227.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt227.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1313915741/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-517051391/2000000000) := imul_px (-1313915741/5000000000) (-517051391/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (946838051/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (484395869/2500000000) := imul_nn (946838051/5000000000) (484395869/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1241117817/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3260637329/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7534784317/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1902299917/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp345 rp346 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt228.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2690111819/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-662278603/2500000000) := imul_px (-2690111819/10000000000) (-662278603/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (741327417/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (190784207/1250000000) := imul_nn (741327417/5000000000) (190784207/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1757738633/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1936080123/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15810896051/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3995384041/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp347 rp348 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-135066947/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-532578747/2000000000) := imul_px (-135066947/500000000) (-532578747/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (17629471/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (73128477/625000000) := imul_nn (17629471/156250000) (73128477/625000000) hp11 hs11 (by norm_num)
  have hS11 : (407069163/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1209266511/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16375039123/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (828328199/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp349 rp350 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-167461023/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1321747783/5000000000) := imul_px (-167461023/625000000) (-1321747783/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (163698841/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (4291923/50000000) := imul_nn (163698841/2000000000) (4291923/50000000) hp12 hs12 (by norm_num)
  have hS12 : (-932619021/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-286845811/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33568572451/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (424893907/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp351 rp352 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt231.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1316773979/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2600346589/10000000000) := imul_px (-1316773979/5000000000) (-2600346589/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (17175473/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (29361549/500000000) := imul_nn (17175473/312500000) (29361549/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2249393/5000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1008643911/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34118187587/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1728937177/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp353 rp354 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt232.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt232.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2571643087/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-508220781/2000000000) := imul_px (-2571643087/10000000000) (-508220781/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (78772663/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (43787827/1250000000) := imul_nn (78772663/2500000000) (43787827/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-7070429087/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6575679549/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34433278239/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8732261539/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp355 rp356 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt233.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt233.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2498940951/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2470954467/10000000000) := imul_px (-2498940951/10000000000) (-2470954467/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (54753757/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (14321353/1000000000) := imul_nn (54753757/5000000000) (14321353/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4784685019/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-282707313/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34542785753/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17536129843/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp357 rp358 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt234.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-483961469/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-598240307/2500000000) := imul_px (-483961469/2000000000) (-598240307/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-14304041/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-305963/78125000) := imul_px (-14304041/2000000000) (-305963/78125000) hp16 hs16 (by norm_num)
  have hS16 : (-11989177383/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2859898811/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8617816387/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17516548211/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp359 rp360 h1 h2
  have hx17 : (3383971/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3397981/1048576) := imul_nn (3383971/1048576) (3397981/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6623/2048) (7005/1048576) (by norm_num) hx17
  have hc17 : (-4981798099/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621941257/625000000) := cos_encl2 _ (6623/2048) (isub (-4981798099/5000000000) (-621941257/625000000) (imul_py (-9957439253/10000000000) (-9957217057/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_nx (-1231389/2000000000) (1231389/2000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-61759467/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-171017957/2000000000) := sin_encl2 _ (6623/2048) (iadd (-61759467/625000000) (-171017957/2000000000) (imul_py (-14400483/156250000) (-184322069/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-831507/125000000) (831507/125000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-584403241/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2308972693/10000000000) := imul_px (-584403241/2500000000) (-2308972693/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-231835539/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-198408907/10000000000) := imul_px (-231835539/10000000000) (-198408907/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14326790347/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13748567937/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (34239430009/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6966937503/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp361 rp362 h1 h2
  have hx18 : (3452241/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3466927/1048576) := imul_nn (3452241/1048576) (3466927/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6757/2048) (7343/1048576) (by norm_num) hx18
  have hc18 : (-4943436561/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4932316093/5000000000) := cos_encl2 _ (6757/2048) (isub (-4943436561/5000000000) (-4932316093/5000000000) (imul_py (-2468968433/2500000000) (-1234453947/1250000000) pt236.1 hd18.1 (by norm_num)) (imul_nx (-1099939/1000000000) (1099939/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-819932647/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1501508639/10000000000) := sin_encl2 _ (6757/2048) (iadd (-819932647/5000000000) (-1501508639/10000000000) (imul_py (-98169139/625000000) (-1570667709/10000000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-6915907/1000000000) (6915907/1000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2252748989/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2222443559/10000000000) := imul_px (-2252748989/10000000000) (-2222443559/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-186823723/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-338281057/10000000000) := imul_px (-186823723/5000000000) (-338281057/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2072442417/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1996376437/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33865782563/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (17248203229/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp363 rp364 h1 h2
  have hx19 : (3516819/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3531373/1048576) := imul_nn (3516819/1048576) (3531373/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6883/2048) (7277/1048576) (by norm_num) hx19
  have hc19 : (-1955141697/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-19033761/19531250) := cos_encl2 _ (6883/2048) (isub (-1955141697/2000000000) (-19033761/19531250) (imul_py (-4880307291/5000000000) (-1952075907/2000000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-15093903/10000000000) (15093903/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-448537307/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2107159013/10000000000) := sin_encl2 _ (6883/2048) (iadd (-448537307/2000000000) (-2107159013/10000000000) (imul_py (-1087474481/5000000000) (-1087448293/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-67737573/10000000000) (67737573/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2166637829/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2135192067/10000000000) := imul_px (-2166637829/10000000000) (-2135192067/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-497057527/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-57709817/1250000000) := imul_px (-497057527/10000000000) (-57709817/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-3749235433/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18106203563/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8342181259/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (17017363961/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp365 rp366 h1 h2
  have hx20 : (3578083/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3592989/1048576) := imul_nn (3578083/1048576) (3592989/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7003/2048) (7453/1048576) (by norm_num) hx20
  have hc20 : (-60224961/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2399190163/2500000000) := cos_encl2 _ (7003/2048) (isub (-60224961/62500000) (-2399190163/2500000000) (imul_py (-9616498663/10000000000) (-9616255749/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-19495097/10000000000) (19495097/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-2811151821/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2674379493/10000000000) := sin_encl2 _ (7003/2048) (iadd (-2811151821/10000000000) (-2674379493/10000000000) (imul_py (-2742800299/10000000000) (-548546203/2000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-34175761/5000000000) (34175761/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2080345041/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2047768027/10000000000) := imul_px (-2080345041/10000000000) (-2047768027/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-606908421/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-142665557/2500000000) := imul_px (-606908421/10000000000) (-142665557/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-10413261103/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2015397159/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (6552363323/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (16732032847/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp367 rp368 h1 h2
  have hx21 : (1818179/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1825725/524288) := imul_nn (1818179/524288) (1825725/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7117/2048) (3773/524288) (by norm_num) hx21
  have hc21 : (-9472565631/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4712602477/5000000000) := cos_encl2 _ (7117/2048) (isub (-9472565631/10000000000) (-4712602477/5000000000) (imul_py (-9449007631/10000000000) (-4724381477/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-11779/5000000) (11779/5000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3341568209/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-641097053/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3341568209/10000000000) (-641097053/2000000000) (imul_py (-3273569121/10000000000) (-3273484353/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-4249943/625000000) (4249943/625000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-498658919/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1961196587/10000000000) := imul_px (-498658919/2500000000) (-1961196587/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-703633147/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-666997353/10000000000) := imul_px (-703633147/10000000000) (-666997353/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11410578941/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22115168177/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (8014545867/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32797068341/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp369 rp370 h1 h2
  have hx22 : (3691921/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3707503/1048576) := imul_nn (3691921/1048576) (3707503/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3613/1024) (7791/1048576) (by norm_num) hx22
  have hc22 : (-4644752689/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2308300803/2500000000) := cos_encl2 _ (3613/1024) (isub (-4644752689/5000000000) (-2308300803/2500000000) (imul_py (-4630741059/5000000000) (-1157653309/1250000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-1401163/500000000) (1401163/500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-3840411193/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-92567001/250000000) := sin_encl2 _ (3613/1024) (iadd (-3840411193/10000000000) (-92567001/250000000) (imul_py (-3771597671/10000000000) (-1885746781/5000000000) pt240.2 hd22.1 (by norm_num)) (imul_nx (-34406761/5000000000) (34406761/5000000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-238759141/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-375141697/2000000000) := imul_px (-238759141/1250000000) (-375141697/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-394825447/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-376096367/5000000000) := imul_px (-394825447/5000000000) (-376096367/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2473123101/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-11995438331/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (15634266287/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (32044875607/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp377 rp378 h1 h2
  have hx23 : (1872507/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1880453/524288) := imul_nn (1872507/524288) (1880453/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3665/1024) (3973/524288) (by norm_num) hx23
  have hc23 : (-1136275681/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-180514653/200000000) := cos_encl2 _ (3665/1024) (isub (-1136275681/1250000000) (-180514653/200000000) (imul_py (-9058099089/10000000000) (-9057839009/10000000000) pt241.1 hd23.1 (by norm_num)) (imul_nx (-32106359/10000000000) (32106359/10000000000) pt241.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1076371151/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-833616057/2000000000) := sin_encl2 _ (3665/1024) (iadd (-1076371151/2500000000) (-833616057/2000000000) (imul_py (-423684327/1000000000) (-4236721619/10000000000) pt241.2 hd23.1 (by norm_num)) (imul_nx (-34320667/5000000000) (34320667/5000000000) pt241.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-73082317/400000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-896006681/5000000000) := imul_px (-73082317/400000000) (-896006681/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-173073531/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-206887791/2500000000) := imul_px (-173073531/2000000000) (-206887791/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-5311657787/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3222861253/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (30403164919/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (31217324443/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp379 rp380 h1 h2
  have hx24 : (948957/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (952867/262144) := imul_nn (948957/262144) (952867/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7429/2048) (1955/262144) (by norm_num) hx24
  have hc24 : (-8877613911/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8807718879/10000000000) := cos_encl2 _ (7429/2048) (isub (-8877613911/10000000000) (-8807718879/10000000000) (imul_py (-176855787/200000000) (-110531793/125000000) pt242.1 hd24.1 (by norm_num)) (imul_nx (-34824561/10000000000) (34824561/10000000000) pt242.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-4735537781/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-920702719/2000000000) := sin_encl2 _ (7429/2048) (iadd (-4735537781/10000000000) (-920702719/2000000000) (imul_py (-4669590617/10000000000) (-4669460759/10000000000) pt242.2 hd24.1 (by norm_num)) (imul_nx (-16486791/2500000000) (16486791/2500000000) pt242.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-218236107/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1710770137/10000000000) := imul_px (-218236107/1250000000) (-1710770137/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-931300091/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-447082479/5000000000) := imul_px (-931300091/10000000000) (-447082479/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28304177791/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27493660161/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (7367966207/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (6064631897/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (332931041/250000000) (13820399313/10000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (3357029603/1000000000) (34682113661/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (-654708321/156250000) (-5132310411/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2493102563/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (3722014843/5000000000) := iadd (2493102563/5000000000) (3722014843/5000000000) (iadd (4688753767/1000000000) (24251256487/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-32372903349/10000000000) (-31316997277/10000000000) hT hS24 (by norm_num)
  have f2 := imul_py (-7403115109/5000000000) (-7137717263/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (-2793900273/1250000000) (-1341247437/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3362490169/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (46723481/80000000) := isub (3362490169/10000000000) (46723481/80000000) (isub (-18097468823/10000000000) (-16510767059/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2493102563/5000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3362490169/10000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (131/256) (33/64) (183/160) (206215/1048576) (2493102563/5000000000) (3362490169/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (363/320) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (729/640) with g2 | g2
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
    rcases le_total t (729/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (363/320) ≤ |s.im| → |s.im| ≤ (183/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c62
end EM

#print axioms EM.RB_T120_c62.zeta_ne_zero_rect
